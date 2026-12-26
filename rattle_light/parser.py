""".rt clause-text parser (trusted-for-meaning, see PROOF.md).

Recursive-descent parser for the clause fragment that actually
occurs in LenaOS-Rattle requires/ensures text, plus loop-invariant
bodies (lambda form). Unsupported syntax raises ParseError with
position; nothing is silently dropped or weakened.

AST (tuples):
  ('binder', name, type_text, op, body)  (x : T) -> body / (x : T) x body
  ('lambda', name, body)
  ('arrow', a, b) ('iff', a, b) ('and', [..]) ('or', [..])
  ('cmp', op, a, b)  op in == != <= < >= >   (from equiv/ne/le/ge)
  ('not', a)
  ('app', head_atom, [args])   juxtaposition application
  ('atom', path)  ('num', int)  ('list', [..])
  ('arith', op, a, b)  op in + - * / % ++

Canonical printing: print_clause(ast) with precedence parentheses.
Property tested: parse(print(ast)) == ast, and print(parse(text))
diffed against whitespace-normalised original clause text over the
whole real tree (census in check.py --parse).
"""
import re

TOKEN_RE = re.compile(r"""
    \s*(?:
      (?P<num>0x[0-9A-Fa-f]+|0o[0-7]+|0b[01]+|[0-9]+)
    | (?P<op>->|→|↔|×|⊎|≡|≢|≤|≥|<=|>=|&&|\+\+|[<>=+\-*/%(),:\[\]¬λ.])
    | (?P<ident>[_A-Za-zℕℤ][A-Za-z0-9_]*\??)
    )""", re.VERBOSE)


class ParseError(ValueError):
    pass


def tokenize(text):
    toks, i = [], 0
    while i < len(text):
        if text[i].isspace():
            i += 1
            continue
        m = TOKEN_RE.match(text, i)
        if not m or m.end() == i:
            raise ParseError(f'bad token at {i}: {text[i:i+20]!r}')
        i = m.end()
        kind = m.lastgroup
        toks.append((kind, m.group(kind),
                     m.start(kind), m.end(kind)))
    toks.append(('eof', '', i, i))
    return toks


CMP = {'≡': '==', '≢': '!=', '≤': '<=', '≥': '>=',
       '<': '<', '>': '>', '<=': '<=', '>=': '>='}


class Parser:
    def __init__(self, text):
        self.toks = tokenize(text)
        self.i = 0
        self.text = text

    def peek(self, k=0):
        return self.toks[min(self.i + k, len(self.toks) - 1)]

    def next(self):
        t = self.toks[self.i]
        self.i += 1
        return t

    def expect(self, val):
        t = self.next()
        if t[1] != val:
            raise ParseError(f'expected {val!r} got {t[1]!r} in {self.text[:80]!r}')
        return t

    def parse(self):
        ast = self.arrow()
        if self.peek()[1] == ',':
            parts = [ast]
            while self.peek()[1] == ',':
                self.next()
                parts.append(self.arrow())
            ast = ('and', parts)
        if self.peek()[0] != 'eof':
            raise ParseError(f'trailing {self.peek()[1]!r} in {self.text[:80]!r}')
        return ast

    def arrow(self):
        # binder: ( name : type ) (->|x) body ; lambda name . body
        if self.peek()[1] == 'λ':
            self.next()
            names = []
            while self.peek()[0] == 'ident':
                names.append(self.next()[1])
            if not names:
                raise ParseError('lambda binder')
            self.expect('.')
            body = self.arrow()
            for name in reversed(names):
                body = ('lambda', name, body)
            return body
        if (self.peek()[1] == '(' and self.peek(1)[0] == 'ident'
                and self.peek(2)[1] == ':'):
            self.next()
            name = self.next()[1]
            self.expect(':')
            depth, parts = 1, []
            while True:
                t = self.next()
                if t[0] == 'eof':
                    raise ParseError('unterminated binder type')
                if t[1] == '(':
                    depth += 1
                elif t[1] == ')':
                    depth -= 1
                    if depth == 0:
                        break
                parts.append(t[1])
            if self.peek()[1] in ('→', '->', '×'):
                op = self.next()[1]
                op = '->' if op in ('→', '->') else 'x'
                return ('binder', name, ' '.join(parts), op, self.arrow())
            if self.peek()[1] == '(':
                # (e : T) (b : U) -> body : sequential binders
                return ('binder', name, ' '.join(parts), 'seq', self.arrow())
            raise ParseError('binder without arrow/times')
        a = self.iff()
        if self.peek()[1] in ('→', '->'):
            self.next()
            return ('arrow', a, self.arrow())
        return a

    def iff(self):
        a = self.disj()
        if self.peek()[1] == '↔':
            self.next()
            return ('iff', a, self.disj())
        return a

    def disj(self):
        parts = [self.conj()]
        while self.peek()[1] == '⊎':
            self.next()
            parts.append(self.conj())
        return parts[0] if len(parts) == 1 else ('or', parts)

    def conj(self):
        parts = [self.cmp()]
        while self.peek()[1] in ('×', '&&'):
            self.next()
            parts.append(self.cmp())
        return parts[0] if len(parts) == 1 else ('and', parts)

    def cmp(self):
        a = self.add()
        if self.peek()[1] in CMP:
            op = CMP[self.next()[1]]
            if self.peek()[1] in ('ℕ', 'ℤ'):
                self.next()  # typed comparison suffix, e.g. <=Z
            return ('cmp', op, a, self.add())
        return a

    def add(self):
        a = self.mul()
        while self.peek()[1] in ('+', '-', '++'):
            op = self.next()[1]
            a = ('arith', op, a, self.mul())
        return a

    def mul(self):
        a = self.app()
        while self.peek()[1] in ('*', '/', '%'):
            op = self.next()[1]
            a = ('arith', op, a, self.app())
        return a

    def app(self):
        if self.peek()[1] == '¬':
            self.next()
            return ('not', self.app())
        head = self.atom()
        if head[0] in ('num', 'list', 'tuple'):
            _t = self.peek(); k, v = _t[0], _t[1]
            if k in ('ident', 'num') or v in ('(', '['):
                raise ParseError('application head is not an atom')
            return head
        args = []
        while True:
            _t = self.peek(); k, v = _t[0], _t[1]
            if k in ('ident', 'num') or v in ('(', '['):
                # binder-looking paren starts a new clause, not an arg,
                # unless it is a plain parenthesised expr: peek pattern
                if v == '(' and self.peek(1)[0] == 'ident' and self.peek(2)[1] == ':':
                    break
                args.append(self.atom())
            else:
                break
        return ('app', head, args) if args else head

    def atom(self):
        _t = self.next(); k, v = _t[0], _t[1]
        if k == 'num':
            nxt = self.peek()
            if nxt[0] == 'ident' and len(_t) > 3 and nxt[2] == _t[3]:
                raise ParseError(f'bad numeral {v}{nxt[1]}')
            return ('num', int(v, 16) if v.startswith('0x') else
                    int(v, 8) if v.startswith('0o') else
                    int(v, 2) if v.startswith('0b') else int(v))
        if v == '(':
            a = self.arrow()
            if self.peek()[1] == ',':
                items = [a]
                while self.peek()[1] == ',':
                    self.next()
                    items.append(self.arrow())
                self.expect(')')
                return ('tuple', items)
            self.expect(')')
            return a
        if v == '[':
            items = []
            if self.peek()[1] != ']':
                items.append(self.arrow())
                while self.peek()[1] == ',':
                    self.next()
                    items.append(self.arrow())
            self.expect(']')
            return ('list', items)
        if v == '_':
            return ('atom', '_')
        if k == 'ident':
            path = v
            while self.peek()[1] == '.':
                # path segment, allowing hyphenated segments (Node-Type)
                save = self.i
                self.next()
                seg = self.next()
                if seg[0] == 'num':
                    path += '.' + seg[1]
                    continue
                if seg[0] != 'ident':
                    self.i = save
                    break
                path += '.' + seg[1]
                # hyphenated segment: Node-Type, field-0. Adjacency
                # matters: `field-0` is one identifier, `x - 0` and
                # `x-0`... x-0 with no spaces is also identifier-like
                # in AnTT paths; arithmetic in clauses is spaced.
                while (self.peek()[1] == '-'
                       and self.peek(1)[0] in ('ident', 'num')
                       and len(self.peek()) > 3
                       and self.peek()[2] == self.toks[self.i - 1][3]
                       and self.peek(1)[2] == self.peek()[3]):
                    self.next()
                    path += '-' + self.next()[1]
            return ('atom', path)
        raise ParseError(f'unexpected {v!r} in {self.text[:80]!r}')


def parse_clause(text):
    try:
        return Parser(text).parse()
    except RecursionError:
        raise ParseError('clause nesting too deep')


# --- canonical printing -------------------------------------------------
PREC = {'arrow': 1, 'binder': 1, 'lambda': 1, 'iff': 2, 'or': 3,
        'and': 4, 'cmp': 5, 'app': 9, 'not': 9}
CMP_TXT = {'==': '≡', '!=': '≢', '<=': '≤', '>=': '≥', '<': '<', '>': '>'}


def _prec(a):
    if a[0] == 'arith':
        return 6 if a[1] in ('+', '-', '++') else 7
    return PREC.get(a[0], 10)


def print_clause(a, ctx=0):
    t = a[0]
    if t == 'atom':
        s = a[1]
    elif t == 'num':
        s = str(a[1])
    elif t == 'tuple':
        s = '(' + ', '.join(print_clause(x) for x in a[1]) + ')'
    elif t == 'list':
        s = '[ ' + ', '.join(print_clause(x) for x in a[1]) + ' ]' if a[1] else '[ ]'
    elif t == 'app':
        s = print_clause(a[1], 10) + ''.join(' ' + print_clause(x, 10) for x in a[2])
    elif t == 'not':
        s = '¬ ' + print_clause(a[1], 9)
    elif t == 'binder':
        s = (f'({a[1]} : {a[2]}) ' + print_clause(a[4], 1) if a[3] == 'seq'
             else f"({a[1]} : {a[2]}) {'→' if a[3] == '->' else '×'} " + print_clause(a[4], 1))
    elif t == 'lambda':
        s = f'λ {a[1]}. ' + print_clause(a[2], 1)
    elif t == 'arrow':
        s = print_clause(a[1], 2) + ' → ' + print_clause(a[2], 1)
    elif t == 'iff':
        s = print_clause(a[1], 3) + ' ↔ ' + print_clause(a[2], 3)
    elif t == 'and':
        s = ' × '.join(print_clause(x, 5) for x in a[1])
    elif t == 'or':
        s = ' ⊎ '.join(print_clause(x, 4) for x in a[1])
    elif t == 'cmp':
        s = print_clause(a[2], 6) + f' {CMP_TXT[a[1]]} ' + print_clause(a[3], 6)
    elif t == 'arith':
        p = _prec(a)
        s = print_clause(a[2], p) + f' {a[1]} ' + print_clause(a[3], p + 1)
    else:
        raise ValueError(a)
    return f'({s})' if _prec(a) < ctx else s


def normalise(text):
    return ' '.join(text.split())
