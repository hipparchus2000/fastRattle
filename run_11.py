#!/usr/bin/env python3
"""fastRattleCheck on LenaOS 1.1 (Rust merged master, unproved).
Basis: 124/124 covers 1.02/Rattle census only. 1.1 has no .rt
contracts; this is census/triage + kernel VC bench, not proof."""
import sys, time, resource, json
sys.path.insert(0, '.')
from rattle_light.classify import report as rt_report
from rattle_light.rust_scan import scan
root = sys.argv[1] if len(sys.argv) > 1 else '/home/hatch/workspace/lenaos-11-integration'
t0 = time.time()
out = {'root': root, 'rt_clauses': rt_report(root), 'rust': scan(root)}
out['seconds'] = round(time.time() - t0, 3)
out['peak_rss_mb'] = round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, 1)
print(json.dumps(out, indent=1))
