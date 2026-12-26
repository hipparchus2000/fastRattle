"""fastRattleCheck Rust-tree scan: LenaOS 1.1 is Rust, not Rattle .rt,
so there are no requires/ensures clauses to extract. This scans the
contract-like surface instead: assert!/debug_assert! expressions
(classified A simple comparison / B bounds-length / C complex),
unwrap/expect, unsafe, unchecked indexing hints, GUID markers.
This is a census + triage, NOT proof. Full Rattle remains the gate.
"""
import re, os
from collections import Counter

SKIP = {'target', '.git'}

def rust_files(root):
    for dp, dns, fns in os.walk(root):
        dns[:] = [d for d in dns if d not in SKIP]
        for fn in sorted(fns):
            if fn.endswith('.rs'):
                yield os.path.join(dp, fn)

def assert_tier(expr):
    if re.search(r'\.len\(\)|\.is_empty\(\)|capacity|bounds|index', expr):
        return 'B'
    if re.search(r'&&|\|\||\(.*\(|::|\.[\w]+\(', expr):
        return 'C'
    return 'A'

def scan(root):
    files = loc = 0
    counts = Counter()
    tiers = Counter()
    per_top = {}
    asserts = []
    for p in rust_files(root):
        files += 1
        text = open(p, encoding='utf-8', errors='replace').read()
        loc += text.count('\n')
        top = os.path.relpath(p, root).split(os.sep)[0]
        c = per_top.setdefault(top, Counter())
        for name, pat in [
            ('assert', r'\bassert!\s*\('), ('debug_assert', r'\bdebug_assert!\s*\('),
            ('unwrap', r'\.unwrap\(\)'), ('expect', r'\.expect\('),
            ('unsafe', r'\bunsafe\b'), ('panic', r'\bpanic!\s*\('),
            ('todo_unimplemented', r'\b(todo|unimplemented)!\s*\('),
            ('guid_marker', r'(?i)\bguid\b'),
            ('checked_arith', r'\.checked_(add|sub|mul|div)\b'),
            ('saturating_arith', r'\.saturating_(add|sub|mul)\b'),
        ]:
            n = len(re.findall(pat, text))
            counts[name] += n; c[name] += n
        for m in re.finditer(r'\b(?:debug_)?assert!\s*\(([^;]{0,200}?)\)\s*;', text):
            expr = ' '.join(m.group(1).split())
            t = assert_tier(expr)
            tiers[t] += 1
            asserts.append({'file': os.path.relpath(p, root), 'tier': t, 'expr': expr[:160]})
    return {
        'rust_files': files, 'rust_loc': loc,
        'counts': dict(counts),
        'assert_tiers': dict(tiers),
        'asserts_classified': len(asserts),
        'per_top': {k: dict(v) for k, v in sorted(per_top.items())},
        'tier_C_asserts_sample': [a for a in asserts if a['tier'] == 'C'][:10],
    }
