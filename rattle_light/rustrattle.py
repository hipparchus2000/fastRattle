"""RustRattle contracts for fastRattleCheck (pilot, 1 Jan 2027).

Syntax (line comments immediately above a fn; attributes/doc
comments may intervene):

    // @contract guid=<component-guid> component=<name>
    // @requires { 0 <= n }
    // @ensures { result <= n }
    fn f(n: usize) -> usize { ... }

Clause bodies use exactly the Rattle clause syntax parsed by
rattle_light.parser (requires/ensures { ... }), so a clause can be
copied verbatim between Rust comments and the Rattle translation.
Multi-line clauses continue on following `//` lines until braces
balance. `@invariant { ... }` may appear inside a function body.

GUID link: guid= must equal the file's LENAOS-LINK guid (when the
file carries one) and, when a GUID index is supplied, must exist in
it with the same component name. The clause identity is
guid + function + sha256(kind+body)[:12]; Rattle clauses carry no
per-clause GUID today, so this is the stable join key.

Checking (checker, NOT proof; full Rattle remains the gate):
 default  extract, GUID validation, parse, tier A/B/C classify
 --deep   + deep analyse per clause, vacuous-requires detection
          (relaxed-unsat implies original unsat), ensures
          tautology-under-requires warning (exact fragment only)
Findings are reported, never silently dropped or weakened.
"""
import hashlib, json, os, re
from collections import Counter
from .classify import tier
from .parser import parse_clause, ParseError
from .rust_scan import rust_files

GUID_RE = re.compile(
    r'[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}')
LINK_RE = re.compile(r'LENAOS-LINK:\s*(\S+)\s+component=(\S+)')
CONTRACT_RE = re.compile(r'^\s*//\s*@contract\b(.*)$')
CLAUSE_RE = re.compile(r'^\s*//\s*@(requires|ensures|invariant)\b\s*(.*)$')
FN_RE = re.compile(
    r'^\s*(?:pub(?:\([^)]*\))?\s+)?(?:const\s+|async\s+|unsafe\s+|'
    r'extern\s+"[^"]*"\s+)*fn\s+([A-Za-z_][A-Za-z0-9_]*)')


def _kv(text):
    return dict(re.findall(r'(\w+)=(\S+)', text))


def extract_file(path, root):
    """Contracts in one .rs file -> list of dicts + findings."""
    with open(path, encoding='utf-8', errors='replace') as fh:
        lines = fh.readlines()
    rel = os.path.relpath(path, root)
    link = None
    for ln in lines[:5]:
        m = LINK_RE.search(ln)
        if m:
            link = {'guid': m.group(1), 'component': m.group(2)}
            break
    out, findings = [], []
    pending = None          # contract block awaiting its fn
    i = 0
    while i < len(lines):
        line = lines[i]
        m = CONTRACT_RE.match(line)
        if m:
            if pending and pending['clauses']:
                findings.append({'file': rel, 'line': pending['line'],
                                 'kind': 'orphan-contract',
                                 'detail': 'contract block not followed '
                                           'by a fn'})
            pending = {'meta': _kv(m.group(1)), 'clauses': [],
                       'line': i + 1}
            i += 1
            continue
        m = CLAUSE_RE.match(line)
        if m:
            kind, rest = m.group(1), m.group(2).strip()
            start = i + 1
            # gather until braces balance
            text = rest
            while text.count('{') > text.count('}') and i + 1 < len(lines):
                i += 1
                nxt = re.sub(r'^\s*//\s?', '', lines[i].rstrip('\n'))
                text += ' ' + nxt.strip()
            body_m = re.match(r'\{(.*)\}\s*$', text, re.S)
            if not body_m:
                findings.append({'file': rel, 'line': start,
                                 'kind': 'malformed-clause',
                                 'detail': text[:80]})
            else:
                body = ' '.join(body_m.group(1).split())
                if pending is None:
                    pending = {'meta': {}, 'clauses': [], 'line': start}
                pending['clauses'].append(
                    {'kind': kind, 'body': body, 'line': start})
            i += 1
            continue
        fm = FN_RE.match(line)
        if fm and pending and pending['clauses']:
            for c in pending['clauses']:
                out.append({**c, 'file': rel, 'function': fm.group(1),
                            'meta': pending['meta'], 'link': link})
            pending = None
        elif pending and pending['clauses'] and line.strip() and \
                not line.lstrip().startswith(('//', '#[', '///')):
            # invariant inside a body attaches to enclosing fn unknown;
            # keep it, function=None, rather than dropping it
            if all(c['kind'] == 'invariant'
                   for c in pending['clauses']):
                for c in pending['clauses']:
                    out.append({**c, 'file': rel, 'function': None,
                                'meta': pending['meta'], 'link': link})
            else:
                findings.append({'file': rel, 'line': pending['line'],
                                 'kind': 'orphan-contract',
                                 'detail': 'contract block not followed '
                                           'by a fn'})
            pending = None
        i += 1
    if pending and pending['clauses']:
        findings.append({'file': rel, 'line': pending['line'],
                         'kind': 'orphan-contract',
                         'detail': 'contract block at end of file'})
    return out, findings


def extract(root):
    clauses, findings = [], []
    for p in rust_files(root):
        c, f = extract_file(p, root)
        clauses += c
        findings += f
    return clauses, findings


def load_guid_index(path):
    if not path or not os.path.exists(path):
        return {}
    with open(path) as fh:
        data = json.load(fh)
    items = data if isinstance(data, list) else data.get('entries', [])
    return {e['guid']: e.get('component', '')
            for e in items if isinstance(e, dict) and 'guid' in e}


def check(root, deep=False, guid_index=None):
    clauses, findings = extract(root)
    index = load_guid_index(guid_index)
    tiers, parsed = Counter(), 0
    deep_status = Counter()
    for c in clauses:
        guid = c['meta'].get('guid', '')
        comp = c['meta'].get('component', '')
        c['clause_id'] = hashlib.sha256(
            (c['kind'] + c['body']).encode()).hexdigest()[:12]
        if not GUID_RE.fullmatch(guid or ''):
            findings.append({'file': c['file'], 'line': c['line'],
                             'kind': 'missing-or-bad-guid',
                             'detail': guid or '(none)'})
        elif c['link'] and guid != c['link']['guid']:
            findings.append({'file': c['file'], 'line': c['line'],
                             'kind': 'guid-mismatch-link',
                             'detail': f"{guid} != {c['link']['guid']}"})
        elif index and guid not in index:
            findings.append({'file': c['file'], 'line': c['line'],
                             'kind': 'guid-not-in-index',
                             'detail': guid})
        elif index and comp and index[guid] != comp:
            findings.append({'file': c['file'], 'line': c['line'],
                             'kind': 'component-mismatch-index',
                             'detail': f"{comp} != {index[guid]}"})
        try:
            parse_clause(c['body'])
            parsed += 1
            c['parsed'] = True
        except ParseError as e:
            c['parsed'] = False
            findings.append({'file': c['file'], 'line': c['line'],
                             'kind': 'unparsed-clause',
                             'detail': str(e)[:100]})
        c['tier'] = tier(c['body'])
        tiers[c['tier']] += 1
        if deep and c['parsed']:
            from .deep import analyse_clause
            r = analyse_clause(c['body'])
            st = r['status'] if r['parsed'] else 'unparsed'
            deep_status[st] += 1
            c['deep'] = st
    if deep:
        findings += _deep_findings(clauses)
    fns = {(c['file'], c['function']) for c in clauses if c['function']}
    # coverage census: every fn definition in tree (regex basis,
    # stated in output), contracted share overall + per top dir
    total_fns, per_top = 0, {}
    contracted_top = Counter(c['file'].split('/')[0] for c in clauses
                             if c['function'])
    seen_fn = set()
    for path in rust_files(root):
        rel = os.path.relpath(path, root)
        top = rel.split(os.sep)[0]
        with open(path, encoding='utf-8', errors='replace') as fh:
            n = sum(1 for ln in fh if FN_RE.match(ln))
        total_fns += n
        per_top[top] = per_top.get(top, 0) + n
    for c in clauses:
        if c['function']:
            seen_fn.add((c['file'].split('/')[0], c['file'],
                         c['function']))
    contracted_by_top = Counter(t for t, _, _ in seen_fn)
    coverage = {
        'basis': 'fn definitions matched by line regex in .rs '
                 'files (excl. target/.git); contracted = fn with '
                 '>=1 @requires/@ensures clause',
        'functions_total': total_fns,
        'functions_contracted': len(fns),
        'functions_contracted_percent': round(
            100 * len(fns) / total_fns, 2) if total_fns else None,
        'clauses_checked': len(clauses),
        'clauses_parsed_percent': round(
            100 * parsed / len(clauses), 1) if clauses else None,
        'tiers_percent': {k: round(100 * v / len(clauses), 1)
                          for k, v in sorted(tiers.items())}
                         if clauses else {},
        'per_top_dir': {t: {'functions_total': n,
                            'functions_contracted':
                                contracted_by_top.get(t, 0),
                            'percent': round(
                                100 * contracted_by_top.get(t, 0) / n, 2)
                            if n else None}
                        for t, n in sorted(per_top.items())},
    }
    return {
        'rust_contract_clauses': len(clauses),
        'contracted_functions': len(fns),
        'parsed': parsed,
        'tiers': dict(tiers),
        'deep_status': dict(deep_status) if deep else None,
        'coverage': coverage,
        'findings': findings,
        'clauses': [{k: c[k] for k in
                     ('file', 'line', 'function', 'kind', 'body',
                      'tier', 'clause_id') if k in c}
                    | {'guid': c['meta'].get('guid', ''),
                       'component': c['meta'].get('component', '')}
                    for c in clauses],
        'proof_status': 'checker only, not proof; full Rattle '
                        'remains the gate',
    }


def _deep_findings(clauses):
    """Vacuous requires / tautological ensures, per function.

    Relaxed encoding: unsat(relaxed requires) => unsat(original),
    so a vacuous-requires finding is sound. Tautology uses the
    exact fragment only (relax=False); failure to prove is not a
    finding. Opaque residue => no finding, recorded in deep_status.
    """
    from .bodycheck import prop_dnf, dnf_and, dnf_proved, unsat, \
        Unsupported
    from .deep import Opaque
    out = []
    by_fn = {}
    for c in clauses:
        if c['function'] and c.get('parsed'):
            by_fn.setdefault((c['file'], c['function']), []).append(c)
    for (f, fn), cs in sorted(by_fn.items()):
        reqs = [c for c in cs if c['kind'] == 'requires']
        enss = [c for c in cs if c['kind'] == 'ensures']
        if not reqs:
            continue
        counter = [0]

        def fresh(p):
            counter[0] += 1
            return f'{p}{counter[0]}'

        try:
            domains = {}
            dnf = [[]]
            for c in reqs:
                dnf = dnf_and(dnf, prop_dnf(parse_clause(c['body']),
                                            domains, fresh,
                                            relax=True))
            dom = list(domains.values())
            if dnf and all(unsat(case + dom) for case in dnf):
                out.append({'file': f, 'line': reqs[0]['line'],
                            'kind': 'vacuous-requires',
                            'detail': f'{fn}: requires unsatisfiable '
                                      f'(relaxed encoding, sound)'})
                continue
        except (Unsupported, Opaque, ParseError):
            continue
        for c in enss:
            try:
                domains = {}
                hyps = [[]]
                for r in reqs:
                    hyps = dnf_and(hyps, prop_dnf(
                        parse_clause(r['body']), domains, fresh,
                        relax=False))
                goal = prop_dnf(parse_clause(c['body']), domains,
                                fresh, relax=False)
                dom = list(domains.values())
                if hyps and all(dnf_proved(case + dom, goal)
                                for case in hyps):
                    out.append({'file': f, 'line': c['line'],
                                'kind': 'ensures-follows-from-'
                                        'requires-only',
                                'detail': f'{fn}: ensures provable '
                                          f'without the body; '
                                          f'weak contract?'})
            except (Unsupported, Opaque, ParseError):
                continue
    return out
