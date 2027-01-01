"""Body-level VC generation against real .rt bodies (opt-in, --bodies).

Fast path (classify.py) is unchanged. This module goes further:
extract functions with requires/ensures, symbolically execute the
simple pure fragment of Rust-like bodies (lets, assignments, if/else,
min/max/clamp, checked/saturating arithmetic, div/mod/shift by
constant, comparisons, bool ops, casts), and discharge VCs:

  requires  |-  ensures[result := body]        (per path, per clause)
  requires  |-  no overflow / div-by-zero / bad shift in body
  requires satisfiable (not vacuous)
  requires + ensures satisfiable (not impossible)
  ensures tautology census

Proof = Fourier-Motzkin certificate, re-checked by trusted
verify_cert. A VC that does not prove is NOT a bug: it is reported
unproved, then a concrete counterexample search (boundary values
from the function text, type bounds, seeded random) evaluates body
and contract exactly. Only a concrete environment satisfying
requires and violating ensures (or overflowing) is reported as a
bug, with the environment as evidence.

Semantics notes (honest limits):
  * Contract arithmetic is mathematical (house convention: wrapping
    is written explicitly with % 2^64 in proved components).
  * Body arithmetic is typed: overflow of a typed operation is an
    obligation. Casts truncate (as in Rust). Division truncates
    toward zero; div/mod symbolic cases split on sign.
  * Unsupported bodies (heap, floats, strings, unknown calls)
    are counted and skipped symbolically, never silently passed;
    concrete counterexample search still runs where the body and
    contract evaluate. Bounded loops unroll; sibling calls inline
    to depth 4 when unambiguous by name+arity.
  * Loop-invariant initiation/consecution needs MIR state mapping
    (now.*) which is not in the tree; we check invariant
    satisfiability over all cases and measure >= 0 under invariant.
"""
import os, re, glob, time, random, json
from fractions import Fraction
from .kernel import lin, prove
from .trusted import verify_cert
from .parser import parse_clause, print_clause, ParseError
from .deep import expr_lin, _cmp_forms, Opaque

MAX_CASES = 32
INT_TYPES = {
    'u8': (0, 255), 'u16': (0, 65535), 'u32': (0, 2**32 - 1),
    'u64': (0, 2**64 - 1), 'u128': (0, 2**128 - 1),
    'usize': (0, 2**64 - 1),
    'i8': (-128, 127), 'i16': (-32768, 32767),
    'i32': (-2**31, 2**31 - 1), 'i64': (-2**63, 2**63 - 1),
    'isize': (-2**63, 2**63 - 1),
}


class Unsupported(Exception):
    pass


# ---------------------------------------------------------------- DNF
# A proposition is DNF: list of cases, each a list of Lin forms
# (conjunction). Complement via De Morgan; cap cases honestly.

def _neg_form(f):
    return lin({v: -c for v, c in f.coeffs}, -f.const, strict=not f.strict)


def dnf_and(a, b):
    out = [x + y for x in a for y in b]
    if len(out) > MAX_CASES:
        raise Unsupported('case explosion (and)')
    return out


def dnf_or(a, b):
    out = a + b
    if len(out) > MAX_CASES:
        raise Unsupported('case explosion (or)')
    return out


def dnf_not(a):
    # not (case1 or case2 ...) = and over cases of (or of neg forms)
    out = [[]]
    for case in a:
        if not case:
            return []                      # not True = False
        out = [c + [_neg_form(f)] for c in out for f in case]
        if len(out) > MAX_CASES:
            raise Unsupported('case explosion (not)')
    return out


def unsat(forms):
    """Certified unsatisfiable? (FM proof of False, cert re-checked)"""
    # False goal is 0 < 0 (strict): 1 <= 0 misses strict
    # contradictions whose Farkas sum is 0 < 0 with zero slack.
    goal = lin({}, 0, strict=True)
    cert = prove(forms, goal)
    return cert is not None and verify_cert(forms, goal, cert)


def _prove_form(hyps, form):
    cert = prove(hyps, form)
    if cert is not None and verify_cert(hyps, form, cert):
        return True
    return unsat(hyps + [_neg_form(form)])


def dnf_proved(hyps, dnf, depth=0):
    """hyps |- dnf by recursive case split (complement DNF
    explodes combinatorially; this prunes on unsat hyps)."""
    if not dnf:
        return unsat(hyps)
    if any(not case for case in dnf):
        return True
    if depth > 24:
        raise Unsupported('proof depth')
    first, rest = dnf[0], dnf[1:]
    if all(_prove_form(hyps, f) for f in first):
        return True
    if unsat(hyps):
        return True
    if not rest:
        return False
    # hyps |- first or rest  iff  for each form f in first,
    # hyps + not f |- rest
    return all(dnf_proved(hyps + [_neg_form(f)], rest, depth + 1)
               for f in first)


# ------------------------------------------------------- prop -> DNF
def prop_dnf(ast, domains, fresh, relax=False, polarity=True):
    """Clause AST -> DNF. Raises Unsupported/Opaque for residue.
    relax=True: polarity-aware weakening for inconsistency checks
    only (opaque -> True in positive position, False in negative;
    fin_le -> <=; binder -> one instantiation). Unsatisfiability
    of the relaxed form implies unsatisfiability of the original;
    satisfiability/tautology of relaxed form proves nothing."""
    t = ast[0]
    if t == 'and':
        out = [[]]
        for p in ast[1]:
            out = dnf_and(out, prop_dnf(p, domains, fresh, relax, polarity))
        return out
    if t == 'or':
        out = []
        for p in ast[1]:
            out = dnf_or(out, prop_dnf(p, domains, fresh, relax, polarity))
        return out
    if t == 'arrow':
        return dnf_or(dnf_not(prop_dnf(ast[1], domains, fresh,
                                       relax, not polarity)),
                      prop_dnf(ast[2], domains, fresh, relax, polarity))
    if t == 'iff':
        a = prop_dnf(ast[1], domains, fresh, relax, polarity)
        b = prop_dnf(ast[2], domains, fresh, relax, polarity)
        return dnf_or(dnf_and(a, b), dnf_and(dnf_not(a), dnf_not(b)))
    if t == 'not':
        return dnf_not(prop_dnf(ast[1], domains, fresh, relax, not polarity))
    if t in ('binder', 'lambda'):
        if relax:
            return prop_dnf(ast[4] if t == 'binder' else ast[2],
                            domains, fresh, relax, polarity)
        raise Unsupported('binder/lambda (forall)')
    if t == 'atom':
        if ast[1] == 'true':
            return [[]]
        if ast[1] == 'false':
            return []
        v = ast[1]
        domains.setdefault('bool:' + v, lin({v: -1}, 0))
        domains.setdefault('boolhi:' + v, lin({v: 1}, -1))
        return [[lin({v: -1}, 1), lin({v: 1}, -1)]]   # v == 1
    if t == 'cmp':
        op, x, y = ast[1], ast[2], ast[3]
        # bool var == proposition  (result == (n <= 16))
        for side, other in ((x, y), (y, x)):
            if op == '==' and side[0] == 'atom' and \
                    other[0] in ('cmp', 'and', 'or', 'arrow', 'iff',
                                 'not', 'app'):
                try:
                    p = prop_dnf(other, domains, fresh, relax, polarity)
                except (Unsupported, Opaque):
                    break
                v = side[1]
                if v in ('true', 'false'):
                    return p if v == 'true' else dnf_not(p)
                domains.setdefault('bool:' + v, lin({v: -1}, 0))
                domains.setdefault('boolhi:' + v, lin({v: 1}, -1))
                eq1 = [[lin({v: -1}, 1), lin({v: 1}, -1)]]
                eq0 = [[lin({v: -1}, 0), lin({v: 1}, 0)]]
                return dnf_or(dnf_and(eq1, p),
                              dnf_and(eq0, dnf_not(p)))
        if op == '!=':
            return dnf_or(prop_dnf(('cmp', '<', x, y), domains, fresh, relax, polarity),
                          prop_dnf(('cmp', '>', x, y), domains, fresh, relax, polarity))
        # Note: constructor/enum coding (deep.py) is NOT used
        # here. Symbolic bodies state enum equalities as plain
        # variable equalities, so a code-variable goal would be
        # unprovable from them (measured regression: 385 -> 374
        # VCs proved). Coding stays in the --deep census and
        # invariant inconsistency checks, where both sides of
        # every equality go through the same coding.
        try:
            return [_cmp_forms(op, x, y, domains, fresh,
                               relax=relax, relaxed=set())]
        except Opaque:
            if relax:
                return [[]] if polarity else []
            raise
    if t == 'app':
        h = ast[1][1] if ast[1][0] == 'atom' else None
        if relax and h in ('specs.fin_le', 'specs.fin_lt',
                           'specs.fin_eq') and len(ast[2]) == 2:
            # fin_le x y implies x <= y (NaN makes it false);
            # linear relaxation, inconsistency-sound only.
            op = {'specs.fin_le': '<=', 'specs.fin_lt': '<',
                  'specs.fin_eq': '=='}[h]
            try:
                return [_cmp_forms(op, ast[2][0], ast[2][1],
                                   domains, fresh, relax=True,
                                   relaxed=set())]
            except Opaque:
                return [[]] if polarity else []
        from .deep import deep_cases
        if not hasattr(fresh, 'code_registry'):
            fresh.code_registry = {}
        cases, opaque = deep_cases(ast, domains, fresh, relax=relax,
                                   registry=fresh.code_registry,
                                   relaxed=set())
        if opaque:
            if relax:
                return [[]] if polarity else []
            raise Unsupported('opaque: ' + opaque[0][:60])
        return cases
    if relax:
        return [[]] if polarity else []
    raise Unsupported(f'prop {t}')


def prove_prop(hyps, ast, domains, fresh):
    """hyps |- clause AST, structurally (no goal DNF explosion)."""
    t = ast[0]
    if t == 'and':
        return all(prove_prop(hyps, p, domains, fresh)
                   for p in ast[1])
    if t == 'or':
        # hyps |- a or rest  iff  hyps + not a |- rest
        first, rest = ast[1][0], ast[1][1:]
        if prove_prop(hyps, first, domains, fresh):
            return True
        if not rest:
            return False
        neg = dnf_not(prop_dnf(first, domains, fresh))
        rest_ast = rest[0] if len(rest) == 1 else ('or', rest)
        return all(prove_prop(hyps + c, rest_ast, domains, fresh)
                   for c in neg)
    if t == 'arrow':
        cases = prop_dnf(ast[1], domains, fresh)
        return all(prove_prop(hyps + c, ast[2], domains, fresh)
                   for c in cases)
    if t == 'iff':
        return (prove_prop(hyps, ('arrow', ast[1], ast[2]),
                           domains, fresh) and
                prove_prop(hyps, ('arrow', ast[2], ast[1]),
                           domains, fresh))
    if t == 'not':
        cases = prop_dnf(ast[1], domains, fresh)
        return all(unsat(hyps + c) for c in cases)
    if t == 'cmp':
        op, x, y = ast[1], ast[2], ast[3]
        for side, other in ((x, y), (y, x)):
            if op == '==' and side[0] == 'atom' and \
                    other[0] in ('cmp', 'and', 'or', 'arrow', 'iff',
                                 'not', 'app'):
                if side[1] == 'true':
                    return prove_prop(hyps, other, domains, fresh)
                if side[1] == 'false':
                    return prove_prop(hyps, ('not', other),
                                      domains, fresh)
                return prove_prop(
                    hyps, ('iff', side, other), domains, fresh)
    dnf = prop_dnf(ast, domains, fresh)
    return dnf_proved(hyps + list(domains.values()), dnf)


# ------------------------------------------------- concrete evaluation
def eval_expr_ast(ast, env):
    """Clause-AST arithmetic expr -> int/Fraction, or raise."""
    t = ast[0]
    if t == 'num':
        return ast[1]
    if t == 'atom':
        if ast[1] == 'true':
            return 1
        if ast[1] == 'false':
            return 0
        if ast[1].startswith('specs.z_neg'):
            return -int(ast[1][11:])
        if ast[1].startswith('specs.z_') and ast[1][8:].isdigit():
            return int(ast[1][8:])
        if ast[1] in env:
            return env[ast[1]]
        raise Unsupported('unbound ' + ast[1])
    if t == 'arith':
        op = ast[1]
        a = eval_expr_ast(ast[2], env)
        b = eval_expr_ast(ast[3], env)
        if op == '+':
            return a + b
        if op == '-':
            return a - b
        if op == '*':
            return a * b
        if op == '/':
            if b == 0:
                raise Unsupported('div0 in contract')
            return int(a / b) if (a < 0) != (b < 0) and a % b else a // b
        if op == '%':
            if b == 0:
                raise Unsupported('mod0 in contract')
            r = abs(a) % abs(b)
            return -r if a < 0 else r
        raise Unsupported('arith ' + op)
    if t == 'app':
        h = ast[1][1] if ast[1][0] == 'atom' else None
        args = ast[2]
        if h == 'length' and len(args) == 1:
            v = 'len:' + print_clause(args[0])
            if v in env:
                return env[v]
            raise Unsupported('unbound length')
        if h == 'specs.nth':
            raise Unsupported('nth concrete')
        if h == 'specs.charCount':
            raise Unsupported('charCount concrete')
        if h in ('pos', 'negsuc') and len(args) == 1:
            a = eval_expr_ast(args[0], env)
            return a if h == 'pos' else -a - 1
        raise Unsupported('app ' + str(h))
    raise Unsupported('expr ' + t)


def eval_prop(ast, env):
    t = ast[0]
    if t == 'and':
        return all(eval_prop(p, env) for p in ast[1])
    if t == 'or':
        return any(eval_prop(p, env) for p in ast[1])
    if t == 'arrow':
        return (not eval_prop(ast[1], env)) or eval_prop(ast[2], env)
    if t == 'iff':
        return eval_prop(ast[1], env) == eval_prop(ast[2], env)
    if t == 'not':
        return not eval_prop(ast[1], env)
    if t == 'atom':
        if ast[1] == 'true':
            return True
        if ast[1] == 'false':
            return False
        if ast[1] in env:
            return bool(env[ast[1]])
        raise Unsupported('unbound ' + ast[1])
    if t == 'cmp':
        op, x, y = ast[1], ast[2], ast[3]
        for side, other in ((x, y), (y, x)):
            if op == '==' and side[0] == 'atom' and \
                    other[0] in ('cmp', 'and', 'or', 'arrow', 'iff',
                                 'not', 'app'):
                return bool(eval_expr_ast(side, env)) == \
                    eval_prop(other, env)
        a = eval_expr_ast(x, env)
        b = eval_expr_ast(y, env)
        return {'==': a == b, '!=': a != b, '<=': a <= b, '<': a < b,
                '>=': a >= b, '>': a > b}[op]
    if t == 'app':
        h = ast[1][1] if ast[1][0] == 'atom' else None
        args = ast[2]
        if h == 'specs.clusterOk':
            return 2 <= eval_expr_ast(args[0], env) <= 268435446
        if h == 'specs.IsPowerOfTwo':
            return eval_expr_ast(args[0], env) in \
                (1, 2, 4, 8, 16, 32, 64, 128)
        if h == 'specs.z_le':
            return eval_expr_ast(args[0], env) <= \
                eval_expr_ast(args[1], env)
        if h == 'specs.z_in':
            return 0 <= eval_expr_ast(args[0], env) <= \
                eval_expr_ast(args[1], env)
        if h == 'specs.z_pos_in':
            return 1 <= eval_expr_ast(args[0], env) <= \
                eval_expr_ast(args[1], env)
        if h == 'specs.z_between':
            return eval_expr_ast(args[1], env) <= \
                eval_expr_ast(args[0], env) <= \
                eval_expr_ast(args[2], env)
        if h == 'specs.andb':
            return bool(eval_expr_ast(args[0], env)) and \
                bool(eval_expr_ast(args[1], env))
        raise Unsupported('app prop ' + str(h))
    raise Unsupported('prop ' + t)


# ------------------------------------------------------- .rt extraction
def _strip(text):
    text = re.sub(r'//[^\n]*', '', text)
    def _str(m):
        content = m.group(0)[1:-1]
        # decoded length approximation: each escape is one char
        n = len(re.sub(r'\\.', 'x', content))
        return f'__str_{n}__'
    text = re.sub(r'"(?:\\.|[^"\\])*"', _str, text)
    def _char(m):
        body = m.group(1)
        try:
            return str(ord(body.encode().decode('unicode_escape')))
        except Exception:
            return '0'
    text = re.sub(r"(?<![\w&])b?'((?:\\.|[^'\\]))'", _char, text)
    return text


def _balanced(text, i, open_c='{', close_c='}'):
    depth, j = 0, i
    while j < len(text):
        if text[j] == open_c:
            depth += 1
        elif text[j] == close_c:
            depth -= 1
            if depth == 0:
                return text[i + 1:j], j + 1
        j += 1
    raise Unsupported('unbalanced')


def extract_functions(root, contracted_only=True):
    out = []
    for f in sorted(glob.glob(os.path.join(
            root, 'components/*/src/*.rt'))):
        comp = f.split('/components/')[1].split('/')[0]
        raw = open(f, encoding='utf-8', errors='replace').read()
        text = _strip(raw)
        consts = {}
        for m in re.finditer(
                r'\bconst\s+([A-Z_][A-Z0-9_]*)\s*:\s*[\w<>\[\] ]+?=\s*([^;]+);',
                text):
            try:
                consts[m.group(1)] = _const_eval(m.group(2), consts)
            except Exception:
                pass
        for m in re.finditer(r'\bfn\s+([A-Za-z_]\w*)\s*(<[^>]*>)?\s*\(',
                             text):
            name = m.group(1)
            try:
                params_txt, j = _balanced(text, m.end() - 1, '(', ')')
            except Unsupported:
                continue
            # return type + contracts until body brace
            rest = text[j:j + 4000]
            contracts = []
            ret = None
            mm = re.match(r'\s*->\s*([^{]+?)(?=\brequires\b|\bensures\b|\{)',
                          rest, re.S)
            pos = j
            if mm:
                ret = ' '.join(mm.group(1).split())
                pos = j + mm.end()
            ok = True
            while True:
                cm = re.match(r'\s*(requires|ensures)\s*\{', text[pos:])
                if not cm:
                    break
                try:
                    body_c, pos2 = _balanced(
                        text, pos + cm.end() - 1)
                except Unsupported:
                    ok = False
                    break
                contracts.append((cm.group(1),
                                  ' '.join(body_c.split())))
                pos = pos2
            if not ok:
                continue
            bm = re.match(r'\s*\{', text[pos:])
            if not bm:
                continue
            try:
                body, _ = _balanced(text, pos + bm.end() - 1)
            except Unsupported:
                continue
            if contracted_only and not contracts:
                continue
            line = text[:m.start()].count('\n') + 1
            out.append({'component': comp, 'name': name, 'line': line,
                        'params_txt': params_txt, 'ret': ret,
                        'contracts': contracts, 'body': body,
                        'consts': consts, 'file': f})
    return out


def _const_eval(expr, consts):
    expr = expr.strip()
    expr = re.sub(r'(\d[\d_]*)(u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|isize)\b',
                  r'\1', expr).replace('_', '')
    for k, v in consts.items():
        expr = re.sub(r'\b' + k + r'\b', str(v), expr)
    if not re.fullmatch(r'[0-9xXa-fA-F\s\+\-\*/%\(\)<>|&^~]+', expr):
        raise ValueError(expr)
    return int(eval(expr, {'__builtins__': {}}, {}))


def parse_params(params_txt):
    params, depth, cur = [], 0, ''
    parts = []
    for ch in params_txt:
        if ch in '<([':
            depth += 1
        elif ch in '>)]':
            depth -= 1
        if ch == ',' and depth == 0:
            parts.append(cur)
            cur = ''
        else:
            cur += ch
    if cur.strip():
        parts.append(cur)
    for p in parts:
        p = p.strip()
        if not p or p in ('self', '&self', '&mut self', 'mut self'):
            params.append(('self', 'self'))
            continue
        m = re.match(r'(?:mut\s+)?([A-Za-z_]\w*)\s*:\s*(.+)$', p, re.S)
        if not m:
            params.append((p, '?'))
        else:
            params.append((m.group(1), ' '.join(m.group(2).split())))
    return params


# ------------------------------------------------------- body parser
TOKEN_RE = re.compile(r"""\s*(?:
    (?P<num>0x[0-9A-Fa-f_]+|0b[01_]+|[0-9][0-9_]*)
    (?P<suffix>u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|isize)?
  | (?P<ident>[A-Za-z_]\w*)
  | (?P<op>==|!=|<=|>=|&&|\|\||<<|>>|\+=|-=|\*=|/=|%=|=>|->|\.\.|.)
  )""", re.VERBOSE)


def tokenize_body(text):
    toks, i = [], 0
    while i < len(text):
        if text[i].isspace():
            i += 1
            continue
        m = TOKEN_RE.match(text, i)
        if not m or m.end() == i:
            raise Unsupported(f'bad token {text[i:i+16]!r}')
        i = m.end()
        if m.group('num'):
            v = m.group('num').replace('_', '')
            val = int(v, 16) if v.startswith('0x') else \
                int(v, 2) if v.startswith('0b') else int(v)
            toks.append(('num', val, m.group('suffix')))
        elif m.group('ident'):
            toks.append(('ident', m.group('ident'), None))
        else:
            toks.append(('op', m.group('op'), None))
    toks.append(('eof', '', None))
    return toks


class BodyParser:
    """Rust-subset: statements + expression precedence."""
    def __init__(self, text):
        self.toks = tokenize_body(text)
        self.i = 0

    def peek(self, k=0):
        return self.toks[min(self.i + k, len(self.toks) - 1)]

    def next(self):
        t = self.toks[self.i]
        self.i += 1
        return t

    def expect(self, v):
        t = self.next()
        if t[1] != v:
            raise Unsupported(f'expected {v} got {t[1]}')

    def parse_block(self):
        stmts = []
        while self.peek()[0] != 'eof' and self.peek()[1] != '}':
            s = self.parse_stmt()
            stmts.append(s)
            if s[0] in ('tail', 'return'):
                break
        return stmts

    def parse_stmt(self):
        t = self.peek()
        if t[1] == 'let':
            self.next()
            if self.peek()[1] == 'mut':
                self.next()
            if self.peek()[1] == '(':
                # tuple destructure let (a, b) = expr;
                self.next()
                names = []
                while self.peek()[1] != ')':
                    n = self.next()
                    if n[0] == 'ident':
                        names.append(n[1])
                    elif n[1] != ',':
                        raise Unsupported('let tuple pattern')
                self.expect(')')
                self.expect('=')
                e = self.parse_expr()
                self.expect(';')
                return ('let_tuple', names, e)
            name = self.next()
            if name[0] != 'ident' and name[1] != '_':
                raise Unsupported('let pattern')
            ty = None
            if self.peek()[1] == ':':
                self.next()
                ty = self.next()[1]
                while self.peek()[1] in ('<', '>', '[', ']', '&'):
                    ty += self.next()[1]
            self.expect('=')
            e = self.parse_expr()
            self.expect(';')
            return ('let', name[1], ty, e)
        if t[1] == 'return':
            self.next()
            if self.peek()[1] == ';':
                self.next()
                return ('return', ('num', 0, None))
            e = self.parse_expr()
            if self.peek()[1] == ';':
                self.next()
            return ('return', e)
        if t[1] == 'for':
            self.next()
            name = self.next()
            if name[0] != 'ident':
                raise Unsupported('for pattern')
            if self.next()[1] != 'in':
                raise Unsupported('for in')
            lo = self.parse_expr()
            # range lo..hi parsed as bin? '..' not in levels, so
            # parse_expr stops at '..'
            if self.peek()[1] != '..':
                raise Unsupported('for range')
            self.next()
            inclusive = False
            if self.peek()[1] == '=':
                self.next(); inclusive = True
            hi = self.parse_expr()
            self.expect('{')
            body = self.parse_block()
            self.expect('}')
            return ('for', name[1], lo, hi, inclusive, body)
        if t[1] == 'while':
            self.next()
            cond = self.parse_expr()
            self.expect('{')
            body = self.parse_block()
            self.expect('}')
            return ('while', cond, body)
        if t[1] == 'loop':
            self.next()
            self.expect('{')
            body = self.parse_block()
            self.expect('}')
            return ('while', ('bool', True), body)
        if t[1] in ('break', 'continue'):
            self.next()
            if self.peek()[1] == ';':
                self.next()
            return (t[1],)
        if t[1] == 'assert' and self.peek(1)[1] == '!':
            self.next(); self.next(); self.expect('(')
            e = self.parse_expr()
            # skip message args
            while self.peek()[1] == ',':
                self.next()
                self.parse_expr()
            self.expect(')')
            if self.peek()[1] == ';':
                self.next()
            return ('assert', e)
        # assignment / compound assignment, incl. field targets
        if t[0] == 'ident':
            # scan a.b.c (=|+=|...)
            save = self.i
            parts = [self.next()[1]]
            while self.peek()[1] == '.' and \
                    self.peek(1)[0] == 'ident':
                self.next()
                parts.append(self.next()[1])
            if self.peek()[1] in ('=', '+=', '-=', '*=', '/=', '%='):
                op = self.next()[1]
                e = self.parse_expr()
                self.expect(';')
                target = '.'.join(parts)
                if op == '=':
                    return ('assign', target, e)
                return ('assign', target,
                        ('bin', op[0], ('var', target), e))
            self.i = save
        e = self.parse_expr()
        if self.peek()[1] == ';':
            self.next()
            return ('expr_stmt', e)
        if e[0] in ('if', 'match', 'block') and \
                self.peek()[0] != 'eof' and self.peek()[1] != '}':
            return ('expr_stmt', e)
        return ('tail', e)

    def _pattern(self):
        t = self.next()
        if t[0] == 'num':
            if self.peek()[1] == '..':
                self.next()
                hi = self.next()
                if hi[0] != 'num':
                    raise Unsupported('range pattern')
                return ('range', t[1], hi[1], False)
            return ('lit', t[1])
        if t[1] == '-':
            n = self.next()
            if n[0] != 'num':
                raise Unsupported('neg pattern')
            return ('lit', -n[1])
        if t[1] in ('true', 'false'):
            return ('lit', 1 if t[1] == 'true' else 0)
        if t[0] == 'ident':
            path = t[1]
            while self.peek()[1] == ':' and self.peek(1)[1] == ':':
                self.next(); self.next()
                seg = self.next()
                path += '::' + seg[1]
            if self.peek()[1] == '(':
                raise Unsupported('ctor pattern')
            if path == '_':
                return ('wild',)
            if '::' in path:
                return ('enum', path)
            return ('bind', path)
        raise Unsupported('pattern ' + str(t[1]))

    # precedence: || && cmp | ^ & shift add mul unary postfix
    def parse_expr(self):
        return self._bin(0)

    LEVELS = [('|',), ('||',), ('&&',), ('==', '!=', '<=', '>=', '<', '>'),
              ('|',), ('^',), ('&',), ('<<', '>>'), ('+', '-'),
              ('*', '/', '%')]

    def _bin(self, lvl):
        if lvl >= len(self.LEVELS):
            return self._unary()
        a = self._bin(lvl + 1)
        while self.peek()[1] in self.LEVELS[lvl] and lvl != 0:
            op = self.next()[1]
            b = self._bin(lvl + 1)
            a = ('bin', op, a, b)
        return a

    def _unary(self):
        t = self.peek()
        if t[1] in ('-', '!', '&', '*'):
            self.next()
            if t[1] in ('&', '*'):
                return self._unary()
            return ('un', t[1], self._unary())
        return self._postfix()

    def _postfix(self):
        a = self._atom()
        while True:
            if self.peek()[1] == '.':
                # field or method; .0 tuple index
                save = self.i
                self.next()
                name = self.next()
                if name[0] == 'num':
                    a = ('field', a, str(name[1]))
                    continue
                if name[0] != 'ident':
                    raise Unsupported('field')
                if self.peek()[1] == '(':
                    self.next()
                    args = []
                    if self.peek()[1] != ')':
                        args.append(self.parse_expr())
                        while self.peek()[1] == ',':
                            self.next()
                            args.append(self.parse_expr())
                    self.expect(')')
                    a = ('method', a, name[1], args)
                else:
                    a = ('field', a, name[1])
                continue
            if self.peek()[1] == 'as':
                self.next()
                ty = self.next()[1]
                a = ('cast', a, ty)
                continue
            if self.peek()[1] == '[':
                self.next()
                if self.peek()[1] == '..':
                    raise Unsupported('range index')
                idx = self.parse_expr()
                if self.peek()[1] == '..':
                    raise Unsupported('range index')
                self.expect(']')
                a = ('index', a, idx)
                continue
            if self.peek()[1] == '?':
                raise Unsupported('try ?')
            break
        return a

    def _atom(self):
        t = self.next()
        if t[0] == 'num':
            return ('num', t[1], t[2])
        if t[1] == '(':
            if self.peek()[1] == ')':
                self.next()
                return ('tuple', [])
            e = self.parse_expr()
            if self.peek()[1] == ',':
                elems = [e]
                while self.peek()[1] == ',':
                    self.next()
                    if self.peek()[1] == ')':
                        break
                    elems.append(self.parse_expr())
                self.expect(')')
                return ('tuple', elems)
            self.expect(')')
            return e
        if t[1] == '[':
            elems = []
            if self.peek()[1] != ']':
                elems.append(self.parse_expr())
                if self.peek()[1] == ';':
                    self.next()
                    n = self.parse_expr()
                    self.expect(']')
                    return ('array_repeat', elems[0], n)
                while self.peek()[1] == ',':
                    self.next()
                    if self.peek()[1] == ']':
                        break
                    elems.append(self.parse_expr())
            self.expect(']')
            return ('array', elems)
        if t[1] == '{':
            stmts = self.parse_block()
            self.expect('}')
            return ('block', stmts)
        if t[1] in ('"', "'"):
            # stripped string/char literal: consume to closing quote
            while self.peek()[1] not in (t[1], 'eof'):
                self.next()
            if self.peek()[1] == t[1]:
                self.next()
            return ('string',)
        if t[1] == 'match':
            scrut = self.parse_expr()
            self.expect('{')
            arms = []
            while self.peek()[1] != '}':
                pats = [self._pattern()]
                while self.peek()[1] == '|':
                    self.next()
                    pats.append(self._pattern())
                if self.peek()[1] == 'if':
                    raise Unsupported('match guard')
                self.expect('=>')
                if self.peek()[1] == '{':
                    self.next()
                    body = self.parse_block()
                    self.expect('}')
                    arm = ('block', body)
                else:
                    arm = self.parse_expr()
                arms.append((pats, arm))
                if self.peek()[1] == ',':
                    self.next()
            self.expect('}')
            return ('match', scrut, arms)
        if t[1] == 'if':
            cond = self.parse_expr()
            self.expect('{')
            then = self.parse_block()
            self.expect('}')
            els = None
            if self.peek()[1] == 'else':
                self.next()
                if self.peek()[1] == 'if':
                    els = [('tail', self.parse_expr())]
                else:
                    self.expect('{')
                    els = self.parse_block()
                    self.expect('}')
            return ('if', cond, then, els)
        if t[1] in ('true', 'false'):
            return ('bool', t[1] == 'true')
        if t[0] == 'ident' and t[1].startswith('__str_') and \
                t[1].endswith('__'):
            return ('string', int(t[1][6:-2]))
        if t[0] == 'ident' and t[1].startswith('__closure_'):
            name = t[1][len('__closure_'):-2]
            return ('closure', name, self.parse_expr())
        if t[0] == 'ident':
            # path a::b::c, call f(args)
            path = t[1]
            while self.peek()[1] == ':' and self.peek(1)[1] == ':':
                self.next(); self.next()
                seg = self.next()
                if seg[0] != 'ident':
                    raise Unsupported('path')
                path += '::' + seg[1]
            if self.peek()[1] == '(':
                self.next()
                args = []
                if self.peek()[1] != ')':
                    args.append(self.parse_expr())
                    while self.peek()[1] == ',':
                        self.next()
                        args.append(self.parse_expr())
                self.expect(')')
                return ('call', path, args)
            if self.peek()[1] == '!' and self.peek(1)[1] in ('(', '['):
                self.next()
                open_c = self.next()[1]
                close_c = ')' if open_c == '(' else ']'
                depth, inner = 1, []
                while depth:
                    tok = self.next()
                    if tok[0] == 'eof':
                        raise Unsupported('macro eof')
                    if tok[1] == open_c:
                        depth += 1
                    elif tok[1] == close_c:
                        depth -= 1
                        if depth == 0:
                            break
                    inner.append(tok)
                return ('macro', path, inner)
            if self.peek()[1] == '{' and path[:1].isupper():
                self.next()
                fields = []
                while self.peek()[1] != '}':
                    fname = self.next()
                    if fname[0] != 'ident':
                        raise Unsupported('struct field')
                    if self.peek()[1] == ':':
                        self.next()
                        fields.append((fname[1], self.parse_expr()))
                    else:
                        fields.append((fname[1], ('var', fname[1])))
                    if self.peek()[1] == ',':
                        self.next()
                    elif self.peek()[1] == '.' :
                        raise Unsupported('struct update ..')
                self.expect('}')
                return ('struct', path, fields)
            return ('var', path)
        raise Unsupported(f'atom {t[1]!r}')


# ------------------------------------------------ symbolic execution
# Value: ('lin', coeffs, const, ty) | ('bool', dnf) | ('opaque', why)
# Path: {'conds': [Lin], 'env': {name: Value}, 'obligations':
#        [(label, conds_snapshot, goal_dnf)], 'result': Value|None}

def _lin_val(coeffs, const, ty=None):
    return ('lin', {v: c for v, c in coeffs.items() if c},
            Fraction(const), ty)


def _forms_of_linval(v, op, const):
    """v op const as forms."""
    d = dict(v[1])
    c = v[2] - const
    if op == '<=':
        return [lin(d, c)]
    if op == '<':
        return [lin(d, c, strict=True)]
    if op == '>=':
        return [lin({x: -y for x, y in d.items()}, -c)]
    if op == '>':
        return [lin({x: -y for x, y in d.items()}, -c, strict=True)]
    if op == '==':
        return [lin(d, c), lin({x: -y for x, y in d.items()}, -c)]
    raise Unsupported(op)


class SymExec:
    def __init__(self, consts, param_types, siblings=None, depth=0):
        self.consts = consts
        self.param_types = param_types
        self.siblings = siblings or {}
        self.depth = depth
        self.counter = [0]

    def fresh(self, p):
        self.counter[0] += 1
        return f'{p}{self.counter[0]}'

    def _eval_args(self, args, path):
        paths = [(path, [])]
        for arg in args:
            new = []
            for p, vals in paths:
                for p2, v in self.eval(arg, p):
                    new.append((p2, vals + [v]))
            paths = self._cap(new)
        return paths

    def _inline(self, callee, arg_vals, path, recv_key=None,
                recv_val=None):
        if self.depth >= 4:
            raise Unsupported('inline depth')
        params = parse_params(callee['params_txt'])
        named = [(n, t) for n, t in params if n != 'self']
        if len(named) != len(arg_vals):
            raise Unsupported('inline arity')
        if '_stmts' not in callee:
            callee['_stmts'] = parse_body(callee['body'])
        env = {}
        if recv_key == 'self':
            for k, v in path['env'].items():
                if k.startswith('self.'):
                    env[k] = v
        elif recv_val is not None and recv_val[0] == 'struct':
            for fname, fval in recv_val[2].items():
                env['self.' + fname] = fval
        elif recv_key:
            prefix = recv_key + '.'
            for k, v in path['env'].items():
                if k.startswith(prefix):
                    env['self.' + k[len(prefix):]] = v
        for (name, ty), val in zip(named, arg_vals):
            if ty in INT_TYPES and val[0] == 'lin':
                val = _lin_val(val[1], val[2], ty)
            env[name] = val
        sub = SymExec(callee['consts'],
                      {n: t for n, t in params},
                      self.siblings, self.depth + 1)
        # share fresh counter so generated vars cannot collide
        sub.counter = self.counter
        out = []
        for p, val in sub.exec_block(
                callee['_stmts'],
                {'conds': list(path['conds']), 'env': env,
                 'obligations': list(path['obligations']),
                 'result': None}):
            merged = self._fork(path, p['conds'][len(path['conds']):])
            merged['obligations'] = list(p['obligations'])
            if recv_key == 'self':
                for k, v in p['env'].items():
                    if k.startswith('self.'):
                        merged['env'][k] = v
            elif recv_key:
                for k, v in p['env'].items():
                    if k.startswith('self.'):
                        merged['env'][recv_key + '.' + k[5:]] = v
            out.append((merged, val))
        return self._cap(out)

    def _call_sibling(self, name, args, path, recv_key=None,
                      recv_val=None):
        leaf = name.split('::')[-1]
        cands = self.siblings.get(leaf, [])
        # arity filter: named params == args
        cands = [c for c in cands
                 if len([1 for n, _ in parse_params(c['params_txt'])
                         if n != 'self']) == len(args)]
        if len(cands) != 1:
            raise Unsupported('call ' + name)
        out = []
        for p, vals in self._eval_args(args, path):
            out += self._inline(cands[0], vals, p, recv_key, recv_val)
        return self._cap(out)

    def obligation(self, path, label, goal_dnf):
        path['obligations'].append(
            (label, list(path['conds']), goal_dnf))

    def type_obligation(self, path, val, ty, label):
        if ty in INT_TYPES:
            lo, hi = INT_TYPES[ty]
            goal = dnf_and([_forms_of_linval(val, '>=', lo)],
                           [_forms_of_linval(val, '<=', hi)])
            self.obligation(path, label, goal)

    def eval(self, e, path):
        """-> list of (path, value); path may branch."""
        t = e[0]
        if t == 'num':
            return [(path, _lin_val({}, e[1], e[2]))]
        if t == 'bool':
            return [(path, ('bool', [[]] if e[1] else []))]
        if t == 'var':
            name = e[1]
            if name in path['env']:
                return [(path, path['env'][name])]
            if name.startswith('self.'):
                fld = name[5:]
                if fld.isdigit():
                    return [(path, _lin_val(
                        {'self.field-' + fld: 1}, 0))]
                return [(path, _lin_val(
                    {'self.old.' + fld: 1}, 0))]
            if '::' in name and name.split('::')[-1][:1].isupper():
                # enum variant: contract spelling types.Enum.Variant
                parts = name.split('::')
                return [(path, _lin_val(
                    {'types.' + '.'.join(parts[-2:]): 1}, 0))]
            if name in self.consts:
                return [(path, _lin_val({}, self.consts[name]))]
            if '::' in name:
                leaf = name.split('::')[-1]
                if leaf in self.consts:
                    return [(path, _lin_val({}, self.consts[leaf]))]
                if leaf in ('MAX', 'MIN'):
                    ty = name.split('::')[0]
                    if ty in INT_TYPES:
                        lo, hi = INT_TYPES[ty]
                        return [(path, _lin_val(
                            {}, hi if leaf == 'MAX' else lo, ty))]
            raise Unsupported('unbound var ' + name)
        if t == 'cast':
            out = []
            for p, v in self.eval(e[1], path):
                if v[0] == 'bool':
                    # bool as int: branch
                    for conds, val in ((c, 1) for c in v[1]):
                        p2 = self._fork(p, conds)
                        out.append((p2, _lin_val({}, val, e[2])))
                    for conds in dnf_not(v[1]):
                        p2 = self._fork(p, conds)
                        out.append((p2, _lin_val({}, 0, e[2])))
                    continue
                if v[0] != 'lin':
                    raise Unsupported('cast opaque')
                ty = e[2]
                if ty not in INT_TYPES:
                    raise Unsupported('cast to ' + str(ty))
                lo, hi = INT_TYPES[ty]
                span = hi - lo + 1
                if not v[1] and lo <= v[2] <= hi:
                    out.append((p, _lin_val({}, v[2], ty)))
                elif v[3] in INT_TYPES and \
                        INT_TYPES[v[3]][0] >= lo and \
                        INT_TYPES[v[3]][1] <= hi:
                    out.append((p, _lin_val(v[1], v[2], ty)))
                elif dnf_proved(p['conds'], dnf_and(
                        [_forms_of_linval(v, '>=', lo)],
                        [_forms_of_linval(v, '<=', hi)])):
                    out.append((p, _lin_val(v[1], v[2], ty)))
                else:
                    # truncating cast: result = v - span*k in range.
                    # If v is provably within one span of the range,
                    # split k in {-1,0,1} exactly (integrality);
                    # else k fresh integer var (rational relaxation:
                    # sound for proving, may fail to prove).
                    near = dnf_proved(p['conds'], dnf_and(
                        [_forms_of_linval(v, '>=', lo - span)],
                        [_forms_of_linval(v, '<=', hi + span)]))
                    if near:
                        for kval in (-1, 0, 1):
                            r = _lin_val(v[1], v[2] - span * kval, ty)
                            out.append((self._fork(
                                p, _forms_of_linval(r, '>=', lo) +
                                _forms_of_linval(r, '<=', hi)), r))
                    else:
                        k = self.fresh('castk')
                        coeffs = dict(v[1])
                        coeffs[k] = coeffs.get(k, Fraction(0)) - span
                        r = _lin_val(coeffs, v[2], ty)
                        p = self._fork(
                            p, _forms_of_linval(r, '>=', lo) +
                            _forms_of_linval(r, '<=', hi))
                        out.append((p, r))
            return out
        if t == 'un':
            out = []
            for p, v in self.eval(e[2], path):
                if e[1] == '!':
                    if v[0] != 'bool':
                        raise Unsupported('! non-bool')
                    out.append((p, ('bool', dnf_not(v[1]))))
                elif e[1] == '-':
                    if v[0] != 'lin':
                        raise Unsupported('- non-int')
                    r = _lin_val({x: -c for x, c in v[1].items()},
                                 -v[2], v[3])
                    self.type_obligation(p, r, v[3], 'neg-overflow')
                    out.append((p, r))
            return out
        if t == 'bin':
            return self._bin(e, path)
        if t == 'if':
            out = []
            for p, cond in self.eval(e[1], path):
                cond = self._as_bool(cond)
                if cond[0] != 'bool':
                    raise Unsupported('if non-bool')
                for case in cond[1]:
                    p2 = self._fork(p, case)
                    out += self.exec_block(e[2], p2)
                for case in dnf_not(cond[1]):
                    p2 = self._fork(p, case)
                    if e[3] is None:
                        out.append((p2, _lin_val({}, 0)))
                    else:
                        out += self.exec_block(e[3], p2)
            return self._cap(out)
        if t == 'method':
            return self._method(e, path)
        if t == 'field':
            key = self._recv_key(e)
            if key in path['env']:
                return [(path, path['env'][key])]
            if key.startswith('self.'):
                fld = key[5:]
                if fld.isdigit():
                    return [(path, _lin_val(
                        {'self.field-' + fld: 1}, 0))]
                return [(path, _lin_val(
                    {'self.old.' + fld: 1}, 0))]
            if '.' in key:
                # entry.cluster_high == contract entry.now.cluster_high
                head, rest = key.split('.', 1)
                return [(path, _lin_val(
                    {head + '.now.' + rest: 1}, 0))]
            return [(path, _lin_val({key: 1}, 0))]
        if t == 'index':
            out = []
            for p, idx in self.eval(e[2], path):
                if idx[0] != 'lin':
                    raise Unsupported('index non-int')
                key = self._recv_key(e[1]) if e[1][0] in \
                    ('var', 'field') else 'arr'
                self.obligation(p, 'index-bounds', dnf_and(
                    [_forms_of_linval(idx, '>=', 0)],
                    [[lin({**idx[1], 'len:' + key: -1},
                          idx[2], strict=True)]]))
                out.append((p, _lin_val(
                    {f'idx:{key}:' + str(idx[1]) + str(idx[2]): 1},
                    0)))
            return out
        if t == 'struct':
            # evaluate fields sequentially, value is field dict
            paths = [(path, {})]
            for fname, fexpr in e[2]:
                new = []
                for p, fields in paths:
                    for p2, v in self.eval(fexpr, p):
                        f2 = dict(fields); f2[fname] = v
                        new.append((p2, f2))
                paths = self._cap(new)
            return [(p, ('struct', e[1], fields))
                    for p, fields in paths]
        if t == 'tuple':
            paths = [(path, [])]
            for elem in e[1]:
                new = []
                for p, vals in paths:
                    for p2, v in self.eval(elem, p):
                        new.append((p2, vals + [v]))
                paths = self._cap(new)
            return [(p, ('tuple', vals)) for p, vals in paths]
        if t == 'array':
            paths = [(path, [])]
            for elem in e[1]:
                new = []
                for p, vals in paths:
                    for p2, v in self.eval(elem, p):
                        new.append((p2, vals + [v]))
                paths = self._cap(new)
            return [(p, ('array', vals)) for p, vals in paths]
        if t == 'array_repeat':
            return [(p, ('array', [v]))
                    for p, v in self.eval(e[1], path)]
        if t == 'string':
            if len(e) > 1:
                return [(path, ('array',
                                 [_lin_val({}, 0)] * e[1]))]
            return [(path, ('opaque', 'string'))]
        if t == 'macro':
            if e[1] in ('assert', 'assert_eq', 'debug_assert',
                        'debug_assert_eq'):
                raise Unsupported('macro assert (stmt form only)')
            if e[1] == 'matches':
                # matches!(scrut, pat | pat | ...) tokens: scrut is
                # first expr; reparse from token text is fragile, so
                # patterns are literal/enum tokens after first comma
                toks = e[2]
                # split at first top-level comma
                depth, split = 0, None
                for i, tok in enumerate(toks):
                    if tok[1] in ('(', '[', '{'):
                        depth += 1
                    elif tok[1] in (')', ']', '}'):
                        depth -= 1
                    elif tok[1] == ',' and depth == 0:
                        split = i
                        break
                if split is None:
                    raise Unsupported('matches shape')
                scrut_text = ' '.join(str(tok[1]) for tok in toks[:split])
                scrut = parse_body(scrut_text)[0][1]
                pat_toks = toks[split + 1:]
                pats, cur = [], []
                for tok in pat_toks + [('op', '|')]:
                    if tok[1] == '|':
                        if cur:
                            pats.append(cur)
                        cur = []
                    else:
                        cur.append(tok)
                out = []
                for p, sv in self.eval(scrut, path):
                    if sv[0] != 'lin':
                        raise Unsupported('matches scrutinee')
                    dnf = []
                    for cur in pats:
                        vals = [tok[1] for tok in cur
                                if tok[0] == 'num']
                        idents = [tok[1] for tok in cur
                                  if tok[0] == 'ident']
                        if len(vals) == 1 and not idents:
                            dnf.append(_forms_of_linval(
                                sv, '==', vals[0]))
                        elif idents:
                            var = 'types.' + '.'.join(idents[-2:])
                            d = dict(sv[1])
                            d[var] = d.get(var, Fraction(0)) - 1
                            dnf.append([lin(d, sv[2]),
                                        lin({v: -c for v, c
                                             in d.items()},
                                            -sv[2])])
                        else:
                            raise Unsupported('matches pattern')
                    out.append((p, ('bool', dnf)))
                return out
            if e[1] == 'vec':
                # count top-level commas in token stream
                toks = e[2]
                if any(tok[1] == ';' for tok in toks):
                    return [(path, ('opaque', 'vec repeat'))]
                depth, commas, nonempty = 0, 0, bool(toks)
                for tok in toks:
                    if tok[1] in ('(', '[', '{'):
                        depth += 1
                    elif tok[1] in (')', ']', '}'):
                        depth -= 1
                    elif tok[1] == ',' and depth == 0:
                        commas += 1
                n = commas + 1 if nonempty else 0
                return [(path, ('array', [_lin_val({}, 0)] * n))]
            return [(path, ('opaque', 'macro ' + e[1]))]
        if t == 'block':
            return self.exec_block(e[1], path)
        if t == 'match':
            return self._match(e, path)
        if t == 'closure':
            raise Unsupported('bare closure')
        if t == 'call':
            if e[1] in ('Ok', 'Err', 'Some'):
                if not e[2]:
                    return [(path, ('ctor', e[1], _lin_val({}, 0)))]
                return [(p, ('ctor', e[1], v))
                        for p, v in self.eval(e[2][0], path)]
            if e[1] == 'None':
                return [(path, ('ctor', 'None', _lin_val({}, 0)))]
            return self._call_sibling(e[1], e[2], path)
        raise Unsupported('expr ' + t)

    def _as_bool(self, v):
        if v[0] == 'bool':
            return v
        if v[0] == 'lin':
            # bool stored as 0/1 linear var
            return ('bool', [_forms_of_linval(v, '==', 1)])
        return v

    def _match(self, e, path):
        out = []
        for p, scrut in self.eval(e[1], path):
            exhaustive = any(pat[0] in ('wild', 'bind')
                             for pats, _ in e[2] for pat in pats)
            previous = []
            for pats, arm in e[2]:
                for pat in pats:
                    conds, bind = self._pattern_conds(pat, scrut)
                    bases = [p if conds is None
                             else self._fork(p, conds)]
                    if pat[0] in ('wild', 'bind') and previous:
                        # precise fallthrough conds when cheap;
                        # weak path if negation DNF explodes
                        try:
                            neg = self._pattern_neg(previous, scrut)
                        except Unsupported:
                            neg = None
                        if neg:
                            bases = [self._fork(p, case)
                                     for case in neg]
                    for mp in bases:
                        if bind:
                            mp = self._fork(mp, [])
                            mp['env'][bind] = scrut
                        if arm[0] == 'block':
                            out += self.exec_block(arm[1], mp)
                        else:
                            out += self.eval(arm, mp)
                previous += pats
            if not exhaustive:
                # Fallthrough value unknown. Earlier-arm negation
                # is not encoded: matched-arm paths are exact
                # enough for obligations, and proving ensures for
                # every arm value is stronger than first-match.
                out.append((p, ('opaque', 'match fallthrough')))
        return self._cap(out)

    def _pattern_conds(self, pat, scrut):
        if pat[0] in ('wild',):
            return None, None
        if pat[0] == 'bind':
            return None, pat[1]
        if scrut[0] == 'bool':
            if pat[0] == 'lit':
                return (scrut[1][0] if pat[1] and scrut[1]
                        else []), None
            raise Unsupported('bool pattern')
        if scrut[0] != 'lin':
            raise Unsupported('match scrutinee')
        if pat[0] == 'lit':
            return _forms_of_linval(scrut, '==', pat[1]), None
        if pat[0] == 'range':
            return (_forms_of_linval(scrut, '>=', pat[1]) +
                    _forms_of_linval(scrut, '<=', pat[2])), None
        if pat[0] == 'enum':
            parts = pat[1].split('::')
            var = 'types.' + '.'.join(parts[-2:])
            d = dict(scrut[1])
            d[var] = d.get(var, Fraction(0)) - 1
            return [lin(d, scrut[2]),
                    lin({v: -c for v, c in d.items()}, -scrut[2])], None
        raise Unsupported('pattern ' + pat[0])

    def _pattern_neg(self, pats, scrut):
        # DNF for scrutinee matching none of pats, or None
        if scrut[0] != 'lin':
            return None
        dnf = [[]]
        for pat in pats:
            if pat[0] in ('wild', 'bind'):
                return []
            if pat[0] == 'lit':
                ne = dnf_or([_forms_of_linval(scrut, '<', pat[1])],
                            [_forms_of_linval(scrut, '>', pat[1])])
                dnf = dnf_and(dnf, ne)
            elif pat[0] == 'range':
                ne = dnf_or([_forms_of_linval(scrut, '<', pat[1])],
                            [_forms_of_linval(scrut, '>', pat[2])])
                dnf = dnf_and(dnf, ne)
            elif pat[0] == 'enum':
                parts = pat[1].split('::')
                var = 'types.' + '.'.join(parts[-2:])
                d = dict(scrut[1])
                d[var] = d.get(var, Fraction(0)) - 1
                diff = _lin_val(d, scrut[2])
                ne = dnf_or([_forms_of_linval(diff, '<', 0)],
                            [_forms_of_linval(diff, '>', 0)])
                dnf = dnf_and(dnf, ne)
            else:
                return None
        return dnf

    def _fork(self, path, conds):
        return {'conds': path['conds'] + list(conds),
                'env': dict(path['env']),
                'obligations': list(path['obligations']),
                'result': path.get('result')}

    def _cap(self, paths):
        if len(paths) > MAX_CASES:
            raise Unsupported('path explosion')
        return paths

    def _bin(self, e, path):
        op = e[1]
        if op in ('&&', '||'):
            out = []
            for p, a in self.eval(e[2], path):
                if a[0] != 'bool':
                    raise Unsupported('bool op non-bool')
                # short-circuit: RHS only under appropriate branch;
                # for VC purposes evaluate RHS in both, obligations
                # recorded under their path conds either way is
                # unsound for div0 etc, so branch properly.
                if op == '&&':
                    for case in dnf_not(a[1]):
                        out.append((self._fork(p, case),
                                    ('bool', [])))
                    for case in a[1]:
                        p2 = self._fork(p, case)
                        for p3, b in self.eval(e[3], p2):
                            if b[0] != 'bool':
                                raise Unsupported('&& rhs')
                            out.append((p3, b))
                else:
                    for case in a[1]:
                        out.append((self._fork(p, case),
                                    ('bool', [[]])))
                    for case in dnf_not(a[1]):
                        p2 = self._fork(p, case)
                        for p3, b in self.eval(e[3], p2):
                            if b[0] != 'bool':
                                raise Unsupported('|| rhs')
                            out.append((p3, b))
            return self._cap(out)
        out = []
        for p, a in self.eval(e[2], path):
            for p2, b in self.eval(e[3], p):
                out += self._bin_vals(op, a, b, p2)
        return self._cap(out)

    def _bin_vals(self, op, a, b, path):
        if op in ('==', '!=', '<=', '>=', '<', '>'):
            if a[0] == 'bool' and b[0] == 'bool' and op in ('==', '!='):
                eq = dnf_or(dnf_and(a[1], b[1]),
                            dnf_and(dnf_not(a[1]), dnf_not(b[1])))
                return [(path, ('bool', eq if op == '=='
                                 else dnf_not(eq)))]
            if a[0] != 'lin' or b[0] != 'lin':
                raise Unsupported('cmp non-int')
            d = dict(a[1])
            for v, c in b[1].items():
                d[v] = d.get(v, Fraction(0)) - c
            diff = _lin_val(d, a[2] - b[2])
            if op == '!=':
                dnf = dnf_or([_forms_of_linval(diff, '<', 0)],
                             [_forms_of_linval(diff, '>', 0)])
            else:
                dnf = [_forms_of_linval(diff, op, 0)]
            return [(path, ('bool', dnf))]
        if a[0] != 'lin' or b[0] != 'lin':
            raise Unsupported('arith non-int')
        ty = a[3] or b[3]
        if op in ('+', '-'):
            s = 1 if op == '+' else -1
            coeffs = dict(a[1])
            for v, c in b[1].items():
                coeffs[v] = coeffs.get(v, Fraction(0)) + s * c
            r = _lin_val(coeffs, a[2] + s * b[2], ty)
            self.type_obligation(path, r, ty, f'overflow {op}')
            return [(path, r)]
        if op == '*':
            if not a[1]:
                r = _lin_val({v: c * a[2] for v, c in b[1].items()},
                             a[2] * b[2], ty)
            elif not b[1]:
                r = _lin_val({v: c * b[2] for v, c in a[1].items()},
                             a[2] * b[2], ty)
            else:
                raise Unsupported('nonlinear *')
            self.type_obligation(path, r, ty, 'overflow *')
            return [(path, r)]
        if op in ('/', '%', '<<', '>>'):
            return self._divmod(op, a, b, path, ty)
        if op in ('&', '|', '^'):
            # constant mask cases: x & (2^k-1) = x % 2^k for x>=0
            if op == '&' and not b[1] and b[2] >= 0 and \
                    (int(b[2]) + 1) & int(b[2]) == 0:
                return self._divmod('%', a, _lin_val({}, b[2] + 1),
                                    path, ty)
            if op == '&' and not a[1] and a[2] >= 0 and \
                    (int(a[2]) + 1) & int(a[2]) == 0:
                return self._divmod('%', b, _lin_val({}, a[2] + 1),
                                    path, ty)
            raise Unsupported('bitwise ' + op)
        raise Unsupported('bin ' + op)

    def _divmod(self, op, a, b, path, ty):
        if op in ('<<', '>>'):
            if b[1] or b[2] < 0 or b[2] > 127:
                raise Unsupported('shift non-const')
            k = int(b[2])
            bits = {'u8': 8, 'u16': 16, 'u32': 32, 'u64': 64,
                    'usize': 64, 'i8': 8, 'i16': 16, 'i32': 32,
                    'i64': 64, 'isize': 64}.get(ty or 'u64', 64)
            self.obligation(path, 'shift-amount',
                            [[lin({}, k - bits + 1)]] if k < bits
                            else [])
            if op == '<<':
                r = _lin_val({v: c * (2 ** k) for v, c in a[1].items()},
                             a[2] * (2 ** k), ty)
                self.type_obligation(path, r, ty, 'overflow <<')
                return [(path, r)]
            return self._divmod('/', a, _lin_val({}, 2 ** k), path, ty)
        if not a[1] and not b[1] and b[2] != 0:
            av, bv = int(a[2]), int(b[2])
            q = abs(av) // abs(bv)
            if (av < 0) != (bv < 0):
                q = -q
            r = av - q * bv
            return [(path, _lin_val({}, q if op == '/' else r, ty))]
        # division/modulo: divisor const or obligation + opaque
        self.obligation(path, 'div-by-zero',
                        dnf_or([_forms_of_linval(b, '<', 0)],
                               [_forms_of_linval(b, '>', 0)]))
        if b[1] or b[2] == 0:
            raise Unsupported('div by non-const')
        k = b[2]
        if k < 0:
            raise Unsupported('div by negative const')
        # a = k*q + r, trunc toward zero: cases a>=0 / a<0
        out = []
        for sign_case, rlo, rhi in (
                (_forms_of_linval(a, '>=', 0), 0, k - 1),
                (_forms_of_linval(a, '<', 0), -(k - 1), 0)):
            p = self._fork(path, sign_case)
            q = self.fresh('divq')
            r = self.fresh('divr')
            # a - k q - r == 0
            coeffs = dict(a[1])
            coeffs[q] = coeffs.get(q, Fraction(0)) - k
            coeffs[r] = coeffs.get(r, Fraction(0)) - 1
            eq = [lin(coeffs, a[2]),
                  lin({v: -c for v, c in coeffs.items()}, -a[2])]
            p = self._fork(p, eq + [lin({r: -1}, rlo),
                                    lin({r: 1}, -rhi)])
            val = _lin_val({q: 1}, 0, ty) if op == '/' else \
                _lin_val({r: 1}, 0, ty)
            out.append((p, val))
        return out

    def _method(self, e, path):
        _, recv, name, args = e
        if name == 'len' and not args:
            # receiver var/field -> length variable
            key = self._recv_key(recv)
            if key.startswith('self.'):
                key = 'self.now.' + key[5:]
            elif '.' in key:
                head, rest = key.split('.', 1)
                key = head + '.now.' + rest
            v = 'len:' + key
            return [(path, _lin_val({v: 1}, 0, 'usize'))]
        if name in ('min', 'max') and len(args) == 1:
            out = []
            for p, a in self.eval(recv, path):
                for p2, b in self.eval(args[0], p):
                    if a[0] != 'lin' or b[0] != 'lin':
                        raise Unsupported('min/max non-int')
                    # a <= b ? (min:a else b) / (max:b else a)
                    d = dict(a[1])
                    for v, c in b[1].items():
                        d[v] = d.get(v, Fraction(0)) - c
                    diff = _lin_val(d, a[2] - b[2])
                    le = _forms_of_linval(diff, '<=', 0)
                    gt = _forms_of_linval(diff, '>', 0)
                    first, second = (a, b) if name == 'min' else (b, a)
                    out.append((self._fork(p2, le), first))
                    out.append((self._fork(p2, gt), second))
            return self._cap(out)
        if name == 'clamp' and len(args) == 2:
            # x.clamp(lo, hi) = min(max(x, lo), hi); obligation lo<=hi
            inner = ('method', ('method', recv, 'max', [args[0]]),
                     'min', [args[1]])
            out = []
            for p, lo in self.eval(args[0], path):
                for p2, hi in self.eval(args[1], p):
                    if lo[0] == 'lin' and hi[0] == 'lin':
                        d = dict(lo[1])
                        for v, c in hi[1].items():
                            d[v] = d.get(v, Fraction(0)) - c
                        self.obligation(
                            p2, 'clamp lo<=hi',
                            [_forms_of_linval(
                                _lin_val(d, lo[2] - hi[2]), '<=', 0)])
                    out += self.eval(inner, p2)
            return self._cap(out)
        if name in ('saturating_add', 'saturating_sub',
                    'saturating_mul') and len(args) == 1:
            out = []
            for p, a in self.eval(recv, path):
                for p2, b in self.eval(args[0], p):
                    if a[0] != 'lin' or b[0] != 'lin':
                        raise Unsupported('saturating non-int')
                    ty = a[3] or b[3] or 'u64'
                    lo, hi = INT_TYPES.get(ty, INT_TYPES['u64'])
                    if name == 'saturating_mul':
                        if a[1] and b[1]:
                            raise Unsupported('saturating_mul nonlinear')
                        coeffs = {v: c * (b[2] if a[1] else a[2])
                                  for v, c in (a[1] or b[1]).items()}
                        raw = _lin_val(coeffs, a[2] * b[2], ty)
                    else:
                        s = 1 if name == 'saturating_add' else -1
                        coeffs = dict(a[1])
                        for v, c in b[1].items():
                            coeffs[v] = coeffs.get(v, Fraction(0)) + s * c
                        raw = _lin_val(coeffs, a[2] + s * b[2], ty)
                    out.append((self._fork(
                        p2, _forms_of_linval(raw, '<', lo)),
                        _lin_val({}, lo, ty)))
                    out.append((self._fork(
                        p2, _forms_of_linval(raw, '>=', lo) +
                        _forms_of_linval(raw, '<=', hi)), raw))
                    out.append((self._fork(
                        p2, _forms_of_linval(raw, '>', hi)),
                        _lin_val({}, hi, ty)))
            return self._cap(out)
        if name in ('saturating_neg', 'wrapping_neg') and not args:
            out = []
            for p, a in self.eval(recv, path):
                if a[0] != 'lin':
                    raise Unsupported(name + ' non-int')
                ty = a[3] or 'i64'
                lo, hi = INT_TYPES.get(ty, INT_TYPES['i64'])
                raw = _lin_val({v: -c for v, c in a[1].items()},
                               -a[2], ty)
                if name == 'saturating_neg':
                    out.append((self._fork(
                        p, _forms_of_linval(raw, '<', lo)),
                        _lin_val({}, lo, ty)))
                    out.append((self._fork(
                        p, _forms_of_linval(raw, '>=', lo) +
                        _forms_of_linval(raw, '<=', hi)), raw))
                    out.append((self._fork(
                        p, _forms_of_linval(raw, '>', hi)),
                        _lin_val({}, hi, ty)))
                else:
                    span = hi - lo + 1
                    k = self.fresh('wrapk')
                    coeffs = dict(raw[1])
                    coeffs[k] = coeffs.get(k, Fraction(0)) - span
                    r = _lin_val(coeffs, raw[2], ty)
                    out.append((self._fork(
                        p, _forms_of_linval(r, '>=', lo) +
                        _forms_of_linval(r, '<=', hi)), r))
            return self._cap(out)
        if name in ('checked_add', 'checked_sub', 'checked_mul'):
            # only supported via .map_or(default, |x| ...) handled
            # in map_or below; bare checked_* is Option: unsupported
            raise Unsupported('bare checked_*')
        if name == 'map_or' and len(args) == 2 and \
                recv[0] == 'method' and recv[2].startswith('checked_'):
            return self._checked_map_or(recv, args, path)
        if name in ('wrapping_add', 'wrapping_sub') and len(args) == 1:
            out = []
            for p, a in self.eval(recv, path):
                for p2, b in self.eval(args[0], p):
                    if a[0] != 'lin' or b[0] != 'lin':
                        raise Unsupported('wrapping non-int')
                    ty = a[3] or b[3] or 'u64'
                    lo, hi = INT_TYPES.get(ty, INT_TYPES['u64'])
                    span = hi - lo + 1
                    s = 1 if name == 'wrapping_add' else -1
                    coeffs = dict(a[1])
                    for v, c in b[1].items():
                        coeffs[v] = coeffs.get(v, Fraction(0)) + s * c
                    raw = _lin_val(coeffs, a[2] + s * b[2], ty)
                    k = self.fresh('wrapk')
                    coeffs2 = dict(raw[1])
                    coeffs2[k] = coeffs2.get(k, Fraction(0)) - span
                    r = _lin_val(coeffs2, raw[2], ty)
                    p3 = self._fork(p2, _forms_of_linval(r, '>=', lo) +
                                    _forms_of_linval(r, '<=', hi))
                    out.append((p3, r))
            return out
        if name in ('is_ok', 'is_err', 'is_some', 'is_none') \
                and not args:
            out = []
            for p, v in self.eval(recv, path):
                if v[0] == 'ctor':
                    want = {'is_ok': 'Ok', 'is_err': 'Err',
                            'is_some': 'Some', 'is_none': 'None'}[name]
                    out.append((p, ('bool',
                                    [[]] if v[1] == want else [])))
                elif v[0] == 'lin':
                    # opaque result tag var, distinct codes
                    code = {'is_ok': 0, 'is_err': 1,
                            'is_some': 2, 'is_none': 3}[name]
                    out.append((p, ('bool', [[
                        lin({'tag:result': -1}, code),
                        lin({'tag:result': 1}, -code)]])))
                else:
                    raise Unsupported(name + ' receiver')
            return out
        if name == 'unwrap_or' and len(args) == 1 and \
                recv[0] == 'method' and recv[2].startswith('checked_'):
            inner = ('method', recv, 'map_or',
                     [args[0], ('closure', '__u', ('var', '__u'))])
            return self._method(inner, path)
        if name == 'unwrap' and not args and \
                recv[0] == 'method' and recv[2].startswith('checked_'):
            # obligation: in range; value = raw
            out = []
            for p, a in self.eval(recv[1], path):
                for p2, b in self.eval(recv[3][0], p):
                    if a[0] != 'lin' or b[0] != 'lin':
                        raise Unsupported('checked unwrap')
                    ty = a[3] or b[3] or 'u64'
                    lo, hi = INT_TYPES.get(ty, INT_TYPES['u64'])
                    sgn = 1 if recv[2] == 'checked_add' else -1
                    coeffs = dict(a[1])
                    for v, c in b[1].items():
                        coeffs[v] = coeffs.get(v, Fraction(0)) + sgn * c
                    raw = _lin_val(coeffs, a[2] + sgn * b[2], ty)
                    self.obligation(p2, 'unwrap checked', dnf_and(
                        [_forms_of_linval(raw, '>=', lo)],
                        [_forms_of_linval(raw, '<=', hi)]))
                    out.append((p2, raw))
            return out
        if name in self.siblings:
            try:
                recv_key = self._recv_key(recv)
            except Unsupported:
                recv_key = None
            recv_val = None
            if recv_key not in (None, 'self'):
                # struct receiver value if available
                try:
                    vals = self.eval(recv, path)
                except Unsupported:
                    vals = [(path, None)]
                out = []
                for p, rv in vals:
                    out += self._call_sibling(name, args, p,
                                              recv_key, rv)
                return self._cap(out)
            return self._call_sibling(name, args, path, recv_key)
        raise Unsupported('method ' + name)

    def _recv_key(self, recv):
        if recv[0] == 'var':
            return recv[1]
        if recv[0] == 'field':
            return self._recv_key(recv[1]) + '.' + recv[2]
        raise Unsupported('len receiver')

    def _checked_map_or(self, recv, args, path):
        # recv = a.checked_add(b); args = [default, |end| expr]
        # closure arg arrives as var 'end'?? parser: |end| expr is
        # not in grammar; handled by preprocessing in parse: see
        # _preprocess_closures. Here args[1] is ('closure', name, e)
        if args[1][0] != 'closure':
            raise Unsupported('map_or closure shape')
        _, cname, cexpr = args[1]
        op = recv[2]
        out = []
        for p, a in self.eval(recv[1], path):
            for p2, b in self.eval(recv[3][0], p):
                if a[0] != 'lin' or b[0] != 'lin':
                    raise Unsupported('checked non-int')
                ty = a[3] or b[3] or 'u64'
                lo, hi = INT_TYPES.get(ty, INT_TYPES['u64'])
                if op == 'checked_mul':
                    if a[1] and b[1]:
                        raise Unsupported('checked_mul nonlinear')
                    coeffs = {v: c * (b[2] if a[1] else a[2])
                              for v, c in (a[1] or b[1]).items()}
                    raw = _lin_val(coeffs, a[2] * b[2], ty)
                else:
                    s = 1 if op == 'checked_add' else -1
                    coeffs = dict(a[1])
                    for v, c in b[1].items():
                        coeffs[v] = coeffs.get(v, Fraction(0)) + s * c
                    raw = _lin_val(coeffs, a[2] + s * b[2], ty)
                # overflow path -> default
                for conds in dnf_or(
                        [_forms_of_linval(raw, '<', lo)],
                        [_forms_of_linval(raw, '>', hi)]):
                    p3 = self._fork(p2, conds)
                    out += self.eval(args[0], p3)
                # ok path -> closure with cname = raw
                p4 = self._fork(p2, _forms_of_linval(raw, '>=', lo) +
                                _forms_of_linval(raw, '<=', hi))
                p4['env'][cname] = raw
                out += self.eval(cexpr, p4)
        return self._cap(out)

    def exec_block(self, stmts, path):
        """-> list of (path, value) for block tail/return value."""
        if not stmts:
            return [(path, _lin_val({}, 0))]
        s, rest = stmts[0], stmts[1:]
        if s[0] == 'let':
            out = []
            for p, v in self.eval(s[3], path):
                if s[2] in INT_TYPES and v[0] == 'lin':
                    v = _lin_val(v[1], v[2], s[2])
                p['env'][s[1]] = v
                out += self.exec_block(rest, p)
            return self._cap(out)
        if s[0] == 'let_tuple':
            out = []
            for p, v in self.eval(s[2], path):
                if v[0] != 'tuple' or len(v[1]) != len(s[1]):
                    raise Unsupported('let tuple value')
                for n, val in zip(s[1], v[1]):
                    if n != '_':
                        p['env'][n] = val
                out += self.exec_block(rest, p)
            return self._cap(out)
        if s[0] == 'assign':
            out = []
            for p, v in self.eval(s[2], path):
                old = p['env'].get(s[1])
                if old and old[0] == 'lin' and v[0] == 'lin' and old[3]:
                    v = _lin_val(v[1], v[2], old[3])
                    self.type_obligation(p, v, old[3],
                                         'assign-overflow')
                p['env'][s[1]] = v
                out += self.exec_block(rest, p)
            return self._cap(out)
        if s[0] == 'assert':
            out = []
            for p, v in self.eval(s[1], path):
                if v[0] != 'bool':
                    raise Unsupported('assert non-bool')
                self.obligation(p, 'assert', v[1])
                for case in v[1]:
                    out += self.exec_block(rest, self._fork(p, case))
            return self._cap(out)
        if s[0] == 'return':
            return self.eval(s[1], path)
        if s[0] == 'expr_stmt':
            out = []
            for p, v in self.eval(s[1], path):
                out += self.exec_block(rest, p)
            return self._cap(out)
        if s[0] in ('break', 'continue'):
            path = self._fork(path, [])
            path['flow'] = s[0]
            return [(path, _lin_val({}, 0))]
        if s[0] == 'for':
            out = []
            for p, lo in self.eval(s[2], path):
                for p2, hi in self.eval(s[3], p):
                    if lo[1] or hi[1]:
                        raise Unsupported('for non-const bounds')
                    start, end = int(lo[2]), int(hi[2])
                    if s[4]:
                        end += 1
                    if end - start > 128 or end < start:
                        raise Unsupported('for range too large')
                    paths = [(p2, _lin_val({}, 0))]
                    for i in range(start, end):
                        new = []
                        for pp, _ in paths:
                            pp = self._fork(pp, [])
                            pp['env'][s[1]] = _lin_val({}, i)
                            for p3, v in self.exec_block(s[5], pp):
                                if p3.get('flow') == 'break':
                                    p3 = self._fork(p3, [])
                                    p3.pop('flow', None)
                                    new.append((p3, v))
                                    # mark done via env flag
                                    p3['env']['__broke__'] = \
                                        _lin_val({}, 1)
                                else:
                                    p3.pop('flow', None)
                                    new.append((p3, v))
                        # drop broke paths from further iterations
                        broke = [(pp, v) for pp, v in new
                                 if '__broke__' in pp['env']]
                        paths = [(pp, v) for pp, v in new
                                 if '__broke__' not in pp['env']]
                        out_broke = broke
                        if not paths:
                            paths = []
                            break
                    else:
                        out_broke = []
                    for pp, v in paths + out_broke:
                        pp['env'].pop('__broke__', None)
                        out += self.exec_block(rest, pp)
            return self._cap(out)
        if s[0] == 'while':
            out = []

            def unroll(p, depth):
                if depth > 64:
                    raise Unsupported('while unroll >64')
                res = []
                for p2, cond in self.eval(s[1], p):
                    cond = self._as_bool(cond)
                    if cond[0] != 'bool':
                        raise Unsupported('while cond')
                    for case in dnf_not(cond[1]):
                        res += self.exec_block(
                            rest, self._fork(p2, case))
                    for case in cond[1]:
                        p3 = self._fork(p2, case)
                        for p4, v in self.exec_block(s[2], p3):
                            if p4.get('flow') == 'break':
                                p4 = self._fork(p4, [])
                                p4.pop('flow', None)
                                res += self.exec_block(rest, p4)
                            else:
                                p4.pop('flow', None)
                                res += unroll(p4, depth + 1)
                return res
            return self._cap(unroll(path, 0))
        if s[0] == 'tail':
            if rest:
                raise Unsupported('tail not last')
            return self.eval(s[1], path)
        raise Unsupported('stmt ' + s[0])


def _preprocess_closures(text):
    """|x| expr inside map_or: rewrite to closure(x, expr) marker
    the parser can read as call. Only simple single-param closures
    whose body runs to the matching close paren of map_or."""
    # handled in token stream instead: see parse_body
    return text


def parse_body(text):
    # closure syntax |name| : replace with a call-shaped marker
    # using a regex that only fires for map_or-style closures
    text = re.sub(r'\|\s*([A-Za-z_]\w*)\s*\|',
                  r'__closure_\1__', text)
    parser = BodyParser(text)
    stmts = parser.parse_block()
    if parser.peek()[0] != 'eof':
        raise Unsupported('trailing body tokens')
    return _fix_closures(stmts)


def _fix_closures(node):
    if isinstance(node, tuple):
        if node[0] == 'var' and node[1].startswith('__closure_'):
            raise Unsupported('closure marker misplaced')
        if node[0] == 'method' and node[2] == 'map_or' and \
                len(node[3]) == 2:
            default, second = node[3]
            if second[0] == 'closure':
                return ('method', _fix_closures(node[1]), 'map_or',
                        [_fix_closures(default), second])
            name, expr = _extract_closure(second)
            return ('method', _fix_closures(node[1]), 'map_or',
                    [_fix_closures(default),
                     ('closure', name, _fix_closures(expr))])
        return tuple(_fix_closures(x) for x in node)
    if isinstance(node, list):
        return [_fix_closures(x) for x in node]
    return node


def _extract_closure(e):
    # marker var appears as leftmost leaf of a bin tree, or alone,
    # or as method receiver, or unary operand
    if e[0] == 'var' and e[1].startswith('__closure_'):
        return e[1][len('__closure_'):-2], e
    if e[0] == 'bin':
        # marker op rest  ->  rest with marker removed is wrong in
        # general; closure body is the whole expr, marker is not
        # part of it. Parser built (marker OP rest); real body is
        # (??) -- we cannot recover. Signal unsupported unless the
        # marker is a comparison operand handled below.
        raise Unsupported('closure body shape (bin)')
    if e[0] == 'method':
        name, _ = _extract_closure(e[1])
        return name, ('method', ('var', name), e[2], e[3])
    raise Unsupported('closure body shape ' + e[0])


# ------------------------------------------------ concrete body eval
class Overflow(Exception):
    pass


class _Break(Exception):
    pass


class _Continue(Exception):
    pass


def eval_body_concrete(stmts, env, consts, siblings=None,
                       depth=0, return_env=False):
    env = dict(env)

    def ev(e):
        t = e[0]
        if t == 'num':
            return e[1]
        if t == 'bool':
            return e[1]
        if t == 'var':
            if e[1] in env:
                return env[e[1]]
            if e[1] in consts:
                return consts[e[1]]
            if '::' in e[1]:
                leaf = e[1].split('::')[-1]
                if leaf in consts:
                    return consts[leaf]
                if leaf[:1].isupper():
                    return e[1]
                ty = e[1].split('::')[0]
                if leaf in ('MAX', 'MIN') and ty in INT_TYPES:
                    lo, hi = INT_TYPES[ty]
                    return hi if leaf == 'MAX' else lo
            raise Unsupported('unbound ' + e[1])
        if t == 'cast':
            v = ev(e[1])
            if isinstance(v, bool):
                v = int(v)
            ty = e[2]
            if ty not in INT_TYPES:
                raise Unsupported('cast')
            lo, hi = INT_TYPES[ty]
            span = hi - lo + 1
            return lo + (v - lo) % span
        if t == 'un':
            v = ev(e[2])
            return (not v) if e[1] == '!' else -v
        if t == 'bin':
            op = e[1]
            if op == '&&':
                return bool(ev(e[2])) and bool(ev(e[3]))
            if op == '||':
                return bool(ev(e[2])) or bool(ev(e[3]))
            a, b = ev(e[2]), ev(e[3])
            if op == '+':
                return a + b
            if op == '-':
                return a - b
            if op == '*':
                return a * b
            if op == '/':
                if b == 0:
                    raise Overflow('div-by-zero')
                q = abs(a) // abs(b)
                return -q if (a < 0) != (b < 0) else q
            if op == '%':
                if b == 0:
                    raise Overflow('mod-by-zero')
                r = abs(a) % abs(b)
                return -r if a < 0 else r
            if op == '<<':
                if b < 0 or b >= 128:
                    raise Overflow('shift')
                return a << b
            if op == '>>':
                if b < 0 or b >= 128:
                    raise Overflow('shift')
                return a >> b
            if op == '&':
                return a & b
            if op == '|':
                return a | b
            if op == '^':
                return a ^ b
            return {'==': a == b, '!=': a != b, '<=': a <= b,
                    '>=': a >= b, '<': a < b, '>': a > b}[op]
        if t == 'if':
            branch = e[2] if ev(e[1]) else (e[3] or [])
            return exec_stmts(branch)
        if t == 'method':
            name = e[2]
            if name == 'len':
                def _key(x):
                    if x[0] == 'var':
                        return x[1]
                    if x[0] == 'field':
                        return _key(x[1]) + '.' + x[2]
                    return None
                key = _key(e[1])
                if key:
                    cands = ['len:' + key]
                    if key.startswith('self.'):
                        cands.append('len:self.now.' + key[5:])
                    elif '.' in key:
                        head, rest = key.split('.', 1)
                        cands.append('len:' + head + '.now.' + rest)
                    for cand in cands:
                        if cand in env:
                            return env[cand]
                    # concrete container value
                    try:
                        rv = ev(e[1])
                    except Unsupported:
                        rv = None
                    if isinstance(rv, (list, tuple, str, dict)):
                        return len(rv)
                raise Unsupported('len concrete')
            recv = ev(e[1]) if not (
                name == 'map_or' and e[1][0] == 'method') else None
            if name == 'min':
                return min(recv, ev(e[3][0]))
            if name == 'max':
                return max(recv, ev(e[3][0]))
            if name == 'clamp':
                lo, hi = ev(e[3][0]), ev(e[3][1])
                if lo > hi:
                    raise Overflow('clamp lo>hi')
                return min(max(recv, lo), hi)
            if name in ('saturating_neg', 'wrapping_neg'):
                ty = env.get('__ty__:' + (e[1][1] if e[1][0] == 'var'
                                          else ''), 'i64')
                lo, hi = INT_TYPES.get(ty, INT_TYPES['i64'])
                raw = -recv
                if name == 'saturating_neg':
                    return min(max(raw, lo), hi)
                return lo + (raw - lo) % (hi - lo + 1)
            if name.startswith('saturating_'):
                # type unknown concretely: use env type hints
                ty = env.get('__ty__:' + (e[1][1] if e[1][0] == 'var'
                                          else ''), 'u64')
                lo, hi = INT_TYPES.get(ty, INT_TYPES['u64'])
                b = ev(e[3][0])
                raw = {'saturating_add': recv + b,
                       'saturating_sub': recv - b,
                       'saturating_mul': recv * b}[name]
                return min(max(raw, lo), hi)
            if name.startswith('wrapping_'):
                ty = env.get('__ty__:' + (e[1][1] if e[1][0] == 'var'
                                          else ''), 'u64')
                lo, hi = INT_TYPES.get(ty, INT_TYPES['u64'])
                b = ev(e[3][0])
                raw = recv + b if name == 'wrapping_add' else recv - b
                return lo + (raw - lo) % (hi - lo + 1)
            if name == 'map_or' and e[1][0] == 'method' and \
                    e[1][2].startswith('checked_'):
                inner = e[1]
                a = ev(inner[1])
                b = ev(inner[3][0])
                ty = env.get('__ty__:' + (inner[1][1]
                                          if inner[1][0] == 'var'
                                          else ''), 'u64')
                lo, hi = INT_TYPES.get(ty, INT_TYPES['u64'])
                raw = {'checked_add': a + b, 'checked_sub': a - b,
                       'checked_mul': a * b}[inner[2]]
                default, closure = e[3]
                if raw < lo or raw > hi:
                    return ev(default)
                env[closure[1]] = raw
                return ev(closure[2])
            if siblings and name in siblings and depth < 4:
                cands = [c for c in siblings[name]
                         if len([1 for n, _ in
                                 parse_params(c['params_txt'])
                                 if n != 'self']) == len(e[3])]
                if len(cands) == 1:
                    callee = cands[0]
                    if '_stmts' not in callee:
                        callee['_stmts'] = parse_body(callee['body'])
                    env2 = {}
                    recv_key = None
                    if e[1][0] == 'var':
                        recv_key = e[1][1]
                    if recv_key == 'self':
                        for k, v in env.items():
                            if k.startswith('self.'):
                                env2[k] = v
                    else:
                        try:
                            rv = ev(e[1])
                        except Unsupported:
                            rv = None
                        if isinstance(rv, dict):
                            for fk, fv in rv.items():
                                env2['self.' + fk] = fv
                        if recv_key:
                            for k, v in env.items():
                                if k.startswith(recv_key + '.'):
                                    env2['self.' +
                                         k[len(recv_key) + 1:]] = v
                    named = [(n, ty) for n, ty in
                             parse_params(callee['params_txt'])
                             if n != 'self']
                    for (n, ty), arg in zip(named, e[3]):
                        env2[n] = ev(arg)
                        env2['__ty__:' + n] = ty
                    result = eval_body_concrete(
                        callee['_stmts'], env2, callee['consts'],
                        siblings, depth + 1)
                    # env2 is copied inside; self mutations are
                    # not visible here, so concrete self-method
                    # mutation is a stated limit (symbolic path
                    # does model it).
                    return result
            raise Unsupported('method ' + name)
        if t == 'match':
            scrut = ev(e[1])
            for pats, arm in e[2]:
                for pat in pats:
                    matched = False
                    if pat[0] == 'wild':
                        matched = True
                    elif pat[0] == 'bind':
                        env[pat[1]] = scrut
                        matched = True
                    elif pat[0] == 'lit':
                        matched = scrut == pat[1] or \
                            (isinstance(scrut, bool) and
                             int(scrut) == pat[1])
                    elif pat[0] == 'range':
                        matched = pat[1] <= scrut <= pat[2]
                    elif pat[0] == 'enum':
                        matched = scrut == pat[1]
                    if matched:
                        return ev(arm) if arm[0] != 'block' \
                            else exec_stmts(arm[1])
            raise Unsupported('match no arm concrete')
        if t == 'struct':
            return {fname: ev(fexpr) for fname, fexpr in e[2]}
        if t == 'tuple':
            return tuple(ev(x) for x in e[1])
        if t == 'array':
            return [ev(x) for x in e[1]]
        if t == 'array_repeat':
            return [ev(e[1])] * int(ev(e[2]))
        if t == 'field':
            recv = ev(e[1])
            if isinstance(recv, dict):
                return recv[e[2]]
            if isinstance(recv, tuple):
                return recv[int(e[2])]
            raise Unsupported('field concrete')
        if t == 'index':
            recv = ev(e[1])
            idx = ev(e[2])
            if isinstance(recv, (list, tuple, str)):
                if idx < 0 or idx >= len(recv):
                    raise Overflow('index out of bounds')
                return recv[idx]
            raise Unsupported('index concrete')
        if t == 'block':
            return exec_stmts(e[1])
        if t == 'string':
            return 'x' * e[1] if len(e) > 1 else ''
        if t == 'macro':
            if e[1] == 'matches':
                toks = e[2]
                depth_t, split = 0, None
                for i, tok in enumerate(toks):
                    if tok[1] in ('(', '[', '{'):
                        depth_t += 1
                    elif tok[1] in (')', ']', '}'):
                        depth_t -= 1
                    elif tok[1] == ',' and depth_t == 0:
                        split = i
                        break
                if split is None:
                    raise Unsupported('matches concrete shape')
                scrut = ev(parse_body(
                    ' '.join(str(tok[1]) for tok in toks[:split]))[0][1])
                pats, cur = [], []
                for tok in toks[split + 1:] + [('op', '|')]:
                    if tok[1] == '|':
                        if cur:
                            pats.append(cur)
                        cur = []
                    else:
                        cur.append(tok)
                for cur in pats:
                    vals = [tok[1] for tok in cur if tok[0] == 'num']
                    idents = [tok[1] for tok in cur
                              if tok[0] == 'ident']
                    if len(vals) == 1 and not idents:
                        if scrut == vals[0]:
                            return True
                    elif idents and scrut == '::'.join(idents):
                        return True
                    elif idents and isinstance(scrut, str) and \
                            scrut.split('::')[-1] == idents[-1]:
                        return True
                return False
            if e[1] == 'vec':
                toks = e[2]
                if any(tok[1] == ';' for tok in toks):
                    semi = [i for i, tok in enumerate(toks)
                            if tok[1] == ';'][0]
                    val = ev(parse_body(' '.join(
                        str(tok[1]) for tok in toks[:semi]))[0][1])
                    n = ev(parse_body(' '.join(
                        str(tok[1])
                        for tok in toks[semi + 1:]))[0][1])
                    if n > 100000:
                        raise Unsupported('vec repeat concrete')
                    return [val] * int(n)
                depth_t, commas = 0, 0
                for tok in toks:
                    if tok[1] in ('(', '[', '{'):
                        depth_t += 1
                    elif tok[1] in (')', ']', '}'):
                        depth_t -= 1
                    elif tok[1] == ',' and depth_t == 0:
                        commas += 1
                return [0] * (commas + 1 if toks else 0)
            return 0
        if t == 'call':
            if e[1] in ('Ok', 'Err', 'Some'):
                return (e[1], ev(e[2][0]) if e[2] else 0)
            if e[1] == 'None':
                return ('None', 0)
            leaf = e[1].split('::')[-1]
            if siblings and leaf in siblings and depth < 4:
                cands = [c for c in siblings[leaf]
                         if len([1 for n, _ in
                                 parse_params(c['params_txt'])
                                 if n != 'self']) == len(e[2])]
                if len(cands) == 1:
                    callee = cands[0]
                    if '_stmts' not in callee:
                        callee['_stmts'] = parse_body(callee['body'])
                    env2 = {}
                    named = [(n, ty) for n, ty in
                             parse_params(callee['params_txt'])
                             if n != 'self']
                    for (n, ty), arg in zip(named, e[2]):
                        env2[n] = ev(arg)
                        env2['__ty__:' + n] = ty
                    return eval_body_concrete(
                        callee['_stmts'], env2, callee['consts'],
                        siblings, depth + 1)
            raise Unsupported('call concrete ' + e[1])
        raise Unsupported('concrete ' + t)

    def exec_stmts(stmts):
        result = 0
        for s in stmts:
            if s[0] == 'let':
                env[s[1]] = ev(s[3])
                if s[2]:
                    env['__ty__:' + s[1]] = s[2]
            elif s[0] == 'let_tuple':
                vals = ev(s[2])
                for n, v in zip(s[1], vals):
                    if n != '_':
                        env[n] = v
            elif s[0] == 'assign':
                env[s[1]] = ev(s[2])
            elif s[0] == 'assert':
                if not ev(s[1]):
                    raise Overflow('assert failed')
            elif s[0] == 'return':
                return ev(s[1])
            elif s[0] == 'expr_stmt':
                ev(s[1])
            elif s[0] == 'for':
                lo, hi = ev(s[2]), ev(s[3])
                if s[4]:
                    hi += 1
                if hi - lo > 100000:
                    raise Unsupported('for too large concrete')
                for i in range(lo, hi):
                    env[s[1]] = i
                    try:
                        exec_stmts(s[5])
                    except _Break:
                        break
                    except _Continue:
                        continue
            elif s[0] == 'while':
                n = 0
                while ev(s[1]):
                    n += 1
                    if n > 100000:
                        raise Unsupported('while too large concrete')
                    try:
                        exec_stmts(s[2])
                    except _Break:
                        break
                    except _Continue:
                        continue
            elif s[0] == 'break':
                raise _Break()
            elif s[0] == 'continue':
                raise _Continue()
            elif s[0] == 'tail':
                result = ev(s[1])
            else:
                raise Unsupported('stmt ' + s[0])
        return result

    result = exec_stmts(stmts)
    return (result, env) if return_env else result


# ------------------------------------------------------- function check
def check_function(fn, rng):
    """Returns dict of VC outcomes + findings."""
    params = parse_params(fn['params_txt'])
    param_types = {}
    domains = {}
    fresh_counter = [0]

    def fresh(p):
        fresh_counter[0] += 1
        return f'{p}{fresh_counter[0]}'

    base_hyps = []
    for name, ty in params:
        param_types[name] = ty
        if ty in INT_TYPES:
            lo, hi = INT_TYPES[ty]
            base_hyps += [lin({name: -1}, lo), lin({name: 1}, -hi)]
        elif ty == 'bool':
            base_hyps += [lin({name: -1}, 0), lin({name: 1}, -1)]
    ret_ty = (fn['ret'] or '').strip()
    if ret_ty in INT_TYPES:
        lo, hi = INT_TYPES[ret_ty]
        base_hyps += [lin({'result': -1}, lo), lin({'result': 1}, -hi)]
    elif ret_ty == 'bool':
        base_hyps += [lin({'result': -1}, 0), lin({'result': 1}, -1)]

    req_asts, ens_asts = [], []
    for kind, body in fn['contracts']:
        try:
            ast = parse_clause(body)
        except ParseError:
            return {'status': 'contract-unparsed'}
        (req_asts if kind == 'requires' else ens_asts).append(
            (body, ast))

    # contract-only checks
    out = {'status': 'checked', 'findings': [],
           'vcs': {'proved': 0, 'unproved': 0}}

    def _run_cex(stmts=None):
        if stmts is None:
            try:
                stmts = parse_body(fn['body'])
            except Unsupported:
                out['cex_checked'] = 0
                return out
        cex = counterexample_search(fn, params, req_asts,
                                    ens_asts, stmts, rng)
        out['cex_checked'] = cex['checked']
        out['findings'] += cex['findings']
        return out
    try:
        req_dnf = [[]]
        for _, ast in req_asts:
            req_dnf = dnf_and(req_dnf,
                              prop_dnf(ast, domains, fresh))
        ens_dnfs = [(body, prop_dnf(ast, domains, fresh), ast)
                    for body, ast in ens_asts]
    except (Unsupported, Opaque) as e:
        # Relaxed consistency check (inconsistency-sound weakening):
        # vacuous requires / impossible contract still detectable.
        out['status'] = 'contract-opaque'
        out['reason'] = str(e)[:100]
        try:
            rdomains = {}
            rreq = [[]]
            for _, ast in req_asts:
                rreq = dnf_and(rreq, prop_dnf(
                    ast, rdomains, fresh, relax=True))
            rens = [prop_dnf(ast, rdomains, fresh, relax=True)
                    for _, ast in ens_asts]
            rdom = list(rdomains.values())
            rlive = [c for c in rreq
                     if not unsat(base_hyps + rdom + c)]
            if req_asts and not rlive:
                out['findings'].append({
                    'kind': 'vacuous-requires',
                    'detail': 'requires unsatisfiable even relaxed'})
            if rlive and rens:
                joint = [[]]
                for d in rens:
                    joint = dnf_and(joint, d)
                if all(unsat(base_hyps + rdom + rc + jc)
                       for rc in rlive for jc in joint):
                    out['findings'].append({
                        'kind': 'impossible-contract',
                        'detail': 'requires+ensures unsatisfiable '
                                  'even relaxed'})
            out['relaxed_consistency_checked'] = True
        except Exception:
            out['relaxed_consistency_checked'] = False
        return _run_cex()
    dom_forms = list(domains.values())
    req_cases = [base_hyps + dom_forms + c for c in req_dnf]
    live_req = [c for c in req_cases if not unsat(c)]
    if req_asts and not live_req:
        out['findings'].append({
            'kind': 'vacuous-requires',
            'detail': 'requires unsatisfiable under type domains; '
                      'ensures proves vacuously'})
    # impossible contract: requires + all ensures unsat
    if live_req and ens_dnfs:
        try:
            joint = [[]]
            for _, d, _a in ens_dnfs:
                joint = dnf_and(joint, d)
        except Unsupported:
            joint = None
        if joint is not None and all(
                unsat(rc + jc) for rc in live_req for jc in joint):
            out['findings'].append({
                'kind': 'impossible-contract',
                'detail': 'requires + ensures unsatisfiable'})
    # tautology census
    def _taut(d, ast):
        try:
            return prove_prop(base_hyps + dom_forms, ast,
                              dict(domains), fresh)
        except Exception:
            return False
    out['ensures_tautology'] = sum(
        1 for _, d, ast in ens_dnfs if _taut(d, ast))

    # body symbolic execution
    try:
        stmts = parse_body(fn['body'])
    except Unsupported as e:
        out['status'] = 'body-unsupported'
        out['reason'] = str(e)[:100]
        out['stmts'] = None
        out['cex_checked'] = 0
        return out
    out['stmts'] = stmts
    env0 = {}
    for name, ty in params:
        if ty in INT_TYPES:
            env0[name] = _lin_val({name: 1}, 0, ty)
        elif ty == 'bool':
            env0[name] = ('bool', [[lin({name: -1}, 1),
                                    lin({name: 1}, -1)]])
    frame_hyps = []
    # frame: self fields mentioned in contracts start at self.old.*
    contract_text = ' '.join(b for _, b in fn['contracts'])
    for fld in sorted(set(re.findall(
            r'self\.(?:old|new|now)\.([A-Za-z_]\w*)', contract_text))):
        env0.setdefault('self.' + fld,
                        _lin_val({'self.old.' + fld: 1}, 0))
        frame_hyps += [lin({'self.now.' + fld: 1,
                            'self.old.' + fld: -1}, 0),
                       lin({'self.now.' + fld: -1,
                            'self.old.' + fld: 1}, 0)]
    sym = SymExec(fn['consts'], param_types,
                  fn.get('_siblings'))
    try:
        paths = sym.exec_block(stmts, {'conds': [], 'env': env0,
                                       'obligations': [],
                                       'result': None})
    except Unsupported as e:
        out['status'] = 'body-unsupported'
        out['reason'] = str(e)[:100]
        return _run_cex(stmts)
    out['paths'] = len(paths)
    unproved = []

    def def_hyps(hyps, name, val):
        """Hyps variants defining contract var `name` = val."""
        if val[0] == 'lin':
            d = dict(val[1])
            d[name] = d.get(name, Fraction(0)) - 1
            return [hyps + [lin(d, val[2]),
                            lin({v: -c for v, c in d.items()},
                                -val[2])]]
        if val[0] == 'bool':
            sub = []
            for case in val[1]:
                sub.append(hyps + case + [lin({name: -1}, 1),
                                          lin({name: 1}, -1)])
            # bool atom value [[v == 1]]: false case is v == 0
            # (bool integrality; rational complement v < 1 is
            # too weak to prove equalities)
            false_cases = None
            if len(val[1]) == 1 and len(val[1][0]) == 2:
                f0, f1 = val[1][0]
                vs = set(f0.vars())
                if len(vs) == 1 and set(f1.vars()) == vs:
                    v = vs.pop()
                    # check forms are v>=1 and v<=1 in some order
                    consts = sorted([f0.const, f1.const])
                    if consts == [Fraction(-1), Fraction(1)]:
                        false_cases = [[lin({v: -1}, 0),
                                        lin({v: 1}, 0)]]
            if false_cases is None:
                try:
                    false_cases = dnf_not(val[1])
                except Unsupported:
                    # Weak false variant (result=0, no negation
                    # conds): proving ensures from weaker hyps is
                    # sound; some ensures will stay unproved.
                    false_cases = [[]]
            for case in false_cases:
                sub.append(hyps + case + [lin({name: -1}, 0),
                                          lin({name: 1}, 0)])
            return sub
        if val[0] == 'struct':
            variants = [hyps]
            for fname, fval in val[2].items():
                variants = [h2 for h in variants
                            for h2 in def_hyps(h, name + '.' + fname,
                                               fval)]
            return variants
        if val[0] == 'tuple':
            variants = [hyps]
            for i, elem in enumerate(val[1]):
                variants = [h2 for h in variants
                            for h2 in def_hyps(h, f'{name}.{i}', elem)]
            return variants
        if val[0] == 'ctor':
            # tag:result == distinct code (deep is_ok encoding)
            code = {'Ok': 0, 'Err': 1, 'Some': 2, 'None': 3}[val[1]]
            h = hyps + [lin({'tag:result': -1}, code),
                        lin({'tag:result': 1}, -code)]
            return def_hyps(h, name + '.ctor_val', val[2]) \
                if val[2][0] in ('lin', 'bool') else [h]
        if val[0] == 'array':
            h = def_hyps(hyps, 'len:' + name,
                         _lin_val({}, len(val[1])))[0]
            return def_hyps(h, 'len:' + name + '.now',
                            _lin_val({}, len(val[1])))
        return [hyps]    # opaque: ensures will not prove

    for rc in live_req:
        for path, val in paths:
            hyps = rc + frame_hyps + path['conds']
            if unsat(hyps):
                continue
            try:
                variants = def_hyps(hyps, 'result', val)
                # self.new.* definitions from final env
                for key, v in sorted(path['env'].items()):
                    if key.startswith('self.') and v[0] in \
                            ('lin', 'bool', 'struct', 'tuple',
                             'ctor'):
                        variants = [h2 for h in variants
                                    for h2 in def_hyps(
                                        h, 'self.new.' + key[5:], v)]
            except Unsupported:
                variants = []
                out['vcs']['unproved'] += len(ens_dnfs)
                unproved.append('definition-case-explosion')
            if variants is None:
                out['vcs']['unproved'] += len(ens_dnfs)
                unproved.append('opaque-result')
                variants = []
            for h in variants:
                if unsat(h):
                    continue
                for body, d, ast in ens_dnfs:
                    try:
                        proved = prove_prop(h, ast, dict(domains),
                                            fresh)
                    except Unsupported:
                        proved = False
                    if proved:
                        out['vcs']['proved'] += 1
                    else:
                        out['vcs']['unproved'] += 1
                        unproved.append(body)
            for label, conds, goal in path['obligations']:
                h = rc + frame_hyps + conds
                if unsat(h):
                    continue
                try:
                    proved = dnf_proved(h, goal)
                except Unsupported:
                    proved = False
                if proved:
                    out['vcs']['proved'] += 1
                else:
                    out['vcs']['unproved'] += 1
                    unproved.append('obligation:' + label)
    out['unproved_samples'] = sorted(set(unproved))[:5]
    # concrete counterexample search if anything unproved, or
    # always for small functions (cheap, catches checker gaps)
    cex = counterexample_search(fn, params, req_asts, ens_asts,
                                stmts, rng)
    out['cex_checked'] = cex['checked']
    out['findings'] += cex['findings']
    return out


def counterexample_search(fn, params, req_asts, ens_asts, stmts, rng):
    int_params = [(n, t) for n, t in params if t in INT_TYPES]
    bool_params = [n for n, t in params if t == 'bool']
    if len(int_params) > 6:
        return {'checked': 0, 'findings': []}
    # Extra sampled state: self/param fields and lengths named in
    # contract or body. Aliases keep contract spelling
    # (self.old/self.now/head.now) and body spelling in sync.
    contract_text = ' '.join(b for _, b in fn['contracts'])
    extra = []          # (key, [aliases])
    self_fields = sorted(set(re.findall(
        r'self\.(?:old|new|now)\.([A-Za-z_]\w*)', contract_text)) |
        set(re.findall(r'\bself\.([A-Za-z_]\w*)', fn['body'])))
    for fld in self_fields:
        if fld in ('len',):
            continue
        extra.append(('self.' + fld,
                      ['self.old.' + fld, 'self.now.' + fld]))
    for head, _ty in params:
        if head == 'self':
            continue
        fields = sorted(set(re.findall(
            re.escape(head) + r'\.(?:old|new|now)\.([A-Za-z_]\w*)',
            contract_text)) |
            set(re.findall(r'\b' + re.escape(head) +
                           r'\.([A-Za-z_]\w*)', fn['body'])))
        for fld in fields:
            if fld in ('len',):
                continue
            extra.append((head + '.' + fld,
                          [head + '.old.' + fld,
                           head + '.now.' + fld]))
    length_keys = set(re.findall(
        r'length\s*\(?\s*([A-Za-z_][\w.]*)', contract_text))
    for key in sorted(length_keys):
        if key == 'result' or key.startswith('result.'):
            continue
        aliases = []
        if key.startswith('self.now.'):
            aliases.append('len:self.' + key[9:])
        elif '.now.' in key:
            aliases.append('len:' + key.replace('.now.', '.', 1))
        extra.append(('len:' + key, aliases))
    # cap dimensions: params first, then extra state
    extra = extra[:max(0, 6 - len(int_params))]
    aliases_of = {k: a for k, a in extra}
    int_params = int_params + [(k, 'u64') for k, _ in extra]
    consts_in_text = set()
    for _, body in fn['contracts']:
        consts_in_text.update(int(x.replace('_', '')) for x in
                              re.findall(r'\b\d[\d_]*\b', body))
    consts_in_text.update(fn['consts'].values())
    consts_in_text.update(int(x.replace('_', '')) for x in
                          re.findall(r'\b\d[\d_]*\b', fn['body']))
    base_vals = {0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 63, 64, 100,
                 127, 128, 255, 256, 1000}
    for c in list(consts_in_text):
        for d in (-2, -1, 0, 1, 2):
            if abs(c + d) < 2**65:
                base_vals.add(c + d)
    findings, checked, attempts = [], 0, 0
    seen = set()

    def try_env(env):
        nonlocal checked, attempts
        attempts += 1
        if attempts > 3000:
            return
        key = tuple(sorted((k, v) for k, v in env.items()
                           if not k.startswith('__')))
        if key in seen:
            return
        seen.add(key)
        env = dict(env)
        for k, aliases in aliases_of.items():
            if k in env:
                for alias in aliases:
                    env.setdefault(alias, env[k])
        try:
            for _, ast in req_asts:
                if not eval_prop(ast, env):
                    return
        except Unsupported:
            return
        try:
            result, final_env = eval_body_concrete(
                stmts, env, fn['consts'], fn.get('_siblings'),
                return_env=True)
            checked += 1
        except Overflow as e:
            checked += 1
            findings.append({'kind': 'body-obligation-violation',
                             'detail': str(e),
                             'env': {k: v for k, v in env.items()
                                     if not k.startswith('__')}})
            return
        except Unsupported:
            return
        env2 = dict(env)
        for k, v in final_env.items():
            if k.startswith('self.') and not k.startswith(
                    ('self.old.', 'self.now.', 'self.new.')):
                env2['self.new.' + k[5:]] = v
        env2['result'] = int(result) if isinstance(result, bool) \
            else result
        if isinstance(result, (list, tuple, str, dict)):
            env2['len:result'] = len(result)
            env2['len:result.now'] = len(result)
        if isinstance(result, dict):
            for fk, fv in result.items():
                if isinstance(fv, (list, tuple, str, dict)):
                    env2['len:result.' + fk] = len(fv)
        for body, ast in ens_asts:
            try:
                ok = eval_prop(ast, env2)
            except Unsupported:
                continue
            if not ok:
                findings.append({
                    'kind': 'ensures-violation',
                    'detail': body,
                    'env': {k: v for k, v in env.items()
                            if not k.startswith('__')},
                    'result': env2['result']})
                return

    def val_set(ty):
        lo, hi = INT_TYPES[ty]
        vals = {v for v in base_vals if lo <= v <= hi}
        vals.update({lo, hi, lo + 1 if lo + 1 <= hi else lo,
                     hi - 1 if hi - 1 >= lo else hi})
        if lo < 0:
            vals.update({-1, -2, -100})
        return sorted(vals)

    if not int_params and not bool_params:
        try_env({})
    elif len(int_params) == 1 and not bool_params:
        n, ty = int_params[0]
        for v in val_set(ty):
            try_env({n: v, '__ty__:' + n: ty})
        lo, hi = INT_TYPES[ty]
        for _ in range(120):
            v = rng.randint(max(lo, -10**6), min(hi, 10**6)) \
                if hi > 10**6 else rng.randint(lo, hi)
            try_env({n: v, '__ty__:' + n: ty})
    else:
        # boundary cross product capped + random
        sets = [val_set(t)[:24] for _, t in int_params]
        import itertools
        for combo in itertools.product(*sets):
            if attempts > 1800:
                break
            env = {}
            for (n, ty), v in zip(int_params, combo):
                env[n] = v
                env['__ty__:' + n] = ty
            if len(bool_params) <= 3:
                for bits in itertools.product(
                        (0, 1), repeat=len(bool_params)):
                    env2 = dict(env)
                    for bp, bit in zip(bool_params, bits):
                        env2[bp] = bit
                    try_env(env2)
            else:
                for bp in bool_params:
                    env[bp] = 1
                try_env(env)
        for _ in range(250):
            env = {}
            for n, ty in int_params:
                lo, hi = INT_TYPES[ty]
                env[n] = rng.choice(
                    [rng.randint(max(lo, -1000), min(hi, 1000)),
                     rng.randint(lo, hi) if hi - lo < 2**63
                     else rng.getrandbits(64)])
                env['__ty__:' + n] = ty
            for bp in bool_params:
                env[bp] = rng.randint(0, 1)
            try_env(env)
    # dedupe findings by kind+detail, keep first env (smallest-ish)
    dedup = {}
    for f in findings:
        dedup.setdefault((f['kind'], f['detail']), f)
    return {'checked': checked, 'findings': list(dedup.values())}


# ------------------------------------------------------- invariants+
def invariant_extra(root):
    """All-case inconsistency + measure >= 0 under invariant.

    Duplicate loop names within a component are distinct
    invariants and are all checked (no dict collapse)."""
    from .invariants import extract_invariants
    invs = extract_invariants(root)
    bodies = [i for i in invs if not i['measure']]
    measures = [i for i in invs if i['measure']]
    by_key = {}
    for inv in bodies:
        by_key.setdefault((inv['component'], inv['name']),
                          []).append(inv)
    stats = {'invariants': len(bodies), 'measures': len(measures),
             'all_cases_sat_checked': 0, 'inconsistent': [],
             'measure_nonneg_proved': 0, 'measure_nonneg_unproved': 0,
             'measure_opaque': 0}
    for inv in bodies:
        domains, counter = {}, [0]

        def fresh(p):
            counter[0] += 1
            return f'{p}{counter[0]}'
        try:
            dnf = prop_dnf(parse_clause(inv['body']), domains, fresh)
        except Exception:
            continue
        dom = list(domains.values())
        stats['all_cases_sat_checked'] += 1
        if all(unsat(dom + c) for c in dnf):
            stats['inconsistent'].append(
                {'component': inv['component'],
                 'name': inv['name'],
                 'body': inv['body'][:160]})
    for m in measures:
        matching = by_key.get((m['component'], m['name']), [])
        if not matching:
            stats['measure_opaque'] += 1
            continue
        proved_all, live_any, opaque = True, False, False
        for inv in matching:
            domains, counter = {}, [0]

            def fresh(p):
                counter[0] += 1
                return f'{p}{counter[0]}'
            try:
                dnf = prop_dnf(parse_clause(inv['body']),
                               domains, fresh)
                mast = parse_clause('(' + m['body'] + ') ≥ 0')
                mdnf = prop_dnf(mast, domains, fresh)
            except Exception:
                opaque = True
                continue
            dom = list(domains.values())
            live = [c for c in dnf if not unsat(dom + c)]
            if live:
                live_any = True
                if not all(dnf_proved(dom + c, mdnf) for c in live):
                    proved_all = False
        if opaque and not live_any:
            stats['measure_opaque'] += 1
        elif live_any and proved_all and not opaque:
            stats['measure_nonneg_proved'] += 1
        elif live_any:
            stats['measure_nonneg_unproved'] += 1
    return stats


# ------------------------------------------------------- report
def body_report(root, seed=20261226):
    t0 = time.time()
    fns = extract_functions(root)
    by_comp = {}
    for f in extract_functions(root, contracted_only=False):
        by_comp.setdefault(f['component'], {}).setdefault(
            f['name'], []).append(f)
    for fn in fns:
        fn['_siblings'] = by_comp.get(fn['component'], {})
    rng = random.Random(seed)
    stats = {'functions_with_contracts': len(fns),
             'status': {}, 'vcs_proved': 0, 'vcs_unproved': 0,
             'cex_envs_checked': 0, 'ensures_tautology': 0,
             'findings': [], 'unproved_functions': [],
             'timeout_functions': [], 'checker_error_functions': []}
    import signal
    def _alarm(sig, frm):
        raise TimeoutError('per-function budget')
    signal.signal(signal.SIGALRM, _alarm)
    for fn in fns:
        try:
            signal.setitimer(signal.ITIMER_REAL, 8)
            r = check_function(fn, rng)
            signal.setitimer(signal.ITIMER_REAL, 0)
        except Exception as e:      # checker bug surface, honest
            signal.setitimer(signal.ITIMER_REAL, 0)
            r = {'status': 'timeout' if isinstance(e, TimeoutError)
                 else 'checker-error',
                 'reason': repr(e)[:160],
                 'findings': [], 'vcs': {'proved': 0, 'unproved': 0}}
        stats['status'][r['status']] = \
            stats['status'].get(r['status'], 0) + 1
        stats['vcs_proved'] += r.get('vcs', {}).get('proved', 0)
        stats['vcs_unproved'] += r.get('vcs', {}).get('unproved', 0)
        stats['cex_envs_checked'] += r.get('cex_checked', 0)
        stats['ensures_tautology'] += r.get('ensures_tautology', 0)
        for f in r.get('findings', []):
            stats['findings'].append({
                'component': fn['component'], 'function': fn['name'],
                'line': fn['line'], **f})
        if r.get('vcs', {}).get('unproved'):
            stats['unproved_functions'].append({
                'component': fn['component'], 'function': fn['name'],
                'line': fn['line'],
                'unproved': r['vcs']['unproved'],
                'samples': r.get('unproved_samples', [])})
        if r['status'] in ('timeout', 'checker-error'):
            stats[r['status'].replace('-', '_') +
                  '_functions'].append({
                      'component': fn['component'],
                      'function': fn['name'], 'line': fn['line'],
                      'reason': r.get('reason', '')})
        if r['status'] == 'checker-error':
            stats['findings'].append({
                'component': fn['component'], 'function': fn['name'],
                'line': fn['line'], 'kind': 'checker-error',
                'detail': r.get('reason', '')})
    stats['invariants_extra'] = invariant_extra(root)
    stats['seconds'] = round(time.time() - t0, 3)
    return stats


if __name__ == '__main__':
    import sys
    root = sys.argv[1] if len(sys.argv) > 1 else \
        '/home/hatch/workspace/rattle-1.1-branch'
    print(json.dumps(body_report(root), indent=1, default=str))
