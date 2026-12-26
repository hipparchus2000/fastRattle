#!/usr/bin/env python3
"""Measured: classifier on real tree, kernel on clause-shaped VCs,
incremental hash over all components. This VM: 4 cores, ~8GB."""
import sys, time, resource, random, os
sys.path.insert(0, '.')
from rattle_light.classify import report, component_hash
from rattle_light.vcgen import check_function
V=lambda n:('var',n); C=lambda n:('const',n)
root='/home/hatch/workspace/lenaos-rattle'
t0=time.time(); r=report(root); print('classify',r,'sec',round(time.time()-t0,2))
comps=sorted(os.listdir(os.path.join(root,'components')))
t0=time.time()
for c in comps: component_hash(root,c)
print('hash',len(comps),'components sec',round(time.time()-t0,2))
rng=random.Random(42); proved=total=0; t0=time.time()
for i in range(1000):
    hi=rng.randint(10,10**6)
    res=check_function([('<=',V('x'),C(hi)),('>=',V('x'),C(0)),('<',V('i'),V('n')),('>=',V('i'),C(0))],
        [('if',('>',V('x'),C(hi//2)),[('assign','y',C(hi//2))],[('assign','y',V('x'))]),
         ('index',V('i'),V('n'))],
        [('<=',V('y'),C(hi))])
    proved+=sum(x['proved'] for x in res); total+=len(res)
print(f'kernel VCs {proved}/{total} proved, sec {round(time.time()-t0,2)}')
print('peak RSS MB',round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024,1))
