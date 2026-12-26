#!/usr/bin/env python3
"""fastRattleCheck: fast inner-loop checker. Does NOT replace Rattle;
full Rattle/AnTT proved build remains the gate. No public claims."""
import sys, time, resource, json
sys.path.insert(0, '.')
from rattle_light.classify import report

if __name__ == '__main__':
    root = sys.argv[1] if len(sys.argv) > 1 else '/home/hatch/workspace/lenaos-rattle'
    t0 = time.time()
    r = report(root)
    r['seconds'] = round(time.time() - t0, 3)
    r['peak_rss_mb'] = round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, 1)
    ab = r['tiers'].get('A', 0) + r['tiers'].get('B', 0)
    r['AB_percent_clauses'] = round(100 * ab / r['clauses'], 1)
    print(json.dumps(r, indent=1))
