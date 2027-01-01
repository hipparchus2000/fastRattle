#!/usr/bin/env python3
"""fastRattleCheck: fast inner-loop checker. Does NOT replace Rattle;
full Rattle/AnTT proved build remains the gate.

Default: fast classify only (sub-second whole-branch budget).
  --parse       clause-text parser census + canonical-print diff
  --deep        deep mode: helper unfolding/case splits, cached
  --invariants  loop-invariant census from proofs/Invariants.antt
  --bodies      body-level VCs + counterexample search (slow, opt-in)
  --rust        RustRattle contracts (@contract/@requires/@ensures)
                in the tree at the path argument; --deep adds deep
                analysis + vacuous/weak contract findings
Deep/invariant/body modes are opt-in and timed separately.
"""
import sys, time, resource, json, os, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rattle_light.classify import report, extract


def parse_census(root):
    from rattle_light.parser import parse_clause, print_clause, normalise
    t0 = time.time()
    clauses = extract(root)
    parsed = exact = roundtrip = canon = 0
    fails = []

    def canonise(s):
        s = s.replace('<=', '≤').replace('>=', '≥') \
             .replace('&&', '×').replace('->', '→')
        return re.sub(r'[\s()]', '', s)

    for c in clauses:
        try:
            ast = parse_clause(c['body'])
        except Exception as e:
            if len(fails) < 10:
                fails.append({'component': c['component'],
                              'body': c['body'][:80], 'error': str(e)[:80]})
            continue
        parsed += 1
        s = print_clause(ast)
        if s == normalise(c['body']):
            exact += 1
        if canonise(s) == canonise(c['body']):
            canon += 1
        if parse_clause(s) == ast:
            roundtrip += 1
    return {'clauses': len(clauses), 'parsed': parsed,
            'exact_canonical_print': exact,
            'canon_equal_mod_parens_ws_ascii_ops': canon,
            'roundtrip_parse_print_parse': roundtrip,
            'seconds': round(time.time() - t0, 3),
            'fail_samples': fails}


if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    flags = {a for a in sys.argv[1:] if a.startswith('--')}
    root = args[0] if args else '/home/hatch/workspace/lenaos-rattle'
    t0 = time.time()
    r = report(root)
    r['seconds'] = round(time.time() - t0, 3)
    r['peak_rss_mb'] = round(
        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, 1)
    ab = r['tiers'].get('A', 0) + r['tiers'].get('B', 0)
    r['AB_percent_clauses'] = round(100 * ab / r['clauses'], 1) if r['clauses'] else None
    if '--parse' in flags:
        r['parse'] = parse_census(root)
    if '--deep' in flags:
        from rattle_light.deep import deep_report
        cache = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                             '.fastrattle-deep-cache.json')
        r['deep'] = deep_report(root, cache_path=cache)
    if '--invariants' in flags:
        from rattle_light.invariants import invariant_report
        r['invariants'] = invariant_report(root)
    if '--rust' in flags:
        from rattle_light.rustrattle import check as rust_check
        idx = os.path.join(root, 'docs', 'GUID-INDEX.json')
        if not os.path.exists(idx):
            idx = '/home/hatch/workspace/lenaos-rattle/docs/GUID-INDEX.json'
        r['rustrattle'] = rust_check(
            root, deep='--deep' in flags, guid_index=idx)
    if '--bodies' in flags:
        from rattle_light.bodycheck import body_report
        r['bodies'] = body_report(root)
    print(json.dumps(r, indent=1, default=str))
