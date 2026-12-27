from reference import *
from itertools import product
from collections import Counter
import json
import sys
sys.dont_write_bytecode=True
from pathlib import Path
from check import metric

def run():
    rng=Random(37377)
    counts=Counter();witness={};active=Counter()
    def test(C,T,w,typ,sample=()):
        z=solve(C,T,w,sample)
        counts[typ]+=1
        active['positive']+=int(z['m']>0)
        active['add_tight']+=int(z['tight_added']>0)
        active['repair']+=int(z['q']>0)
        active['steps']+=z['q']
        assert z['h']<=1
        if z['q'] and typ!='radicals' and z['q']>witness.get('q',0):
            witness.update(z,C=C,T=T,w=w,sample=sorted(sample))
    for x in product((-1,0,1),repeat=9):
        test([x[:3],x[3:6],x[6:]],2,1,'signed_3')
    for x in product((0,1),repeat=16):
        test([x[4*i:4*i+4] for i in range(4)],3,1,'binary_4')
    for n in (4,5,6,7):
        for _ in range(80):
            T=rng.randrange(2,n+1)
            C=[[rng.randrange(-20,21) for j in range(n)] for i in range(n)]
            sample={(rng.randrange(n),rng.randrange(n)) for i in range(n)}
            test(C,T,rng.randrange(1,T),'random',sample)
    for n in (3,4,5):
        for _ in range(12):
            point=lambda:(rng.randrange(4),rng.randrange(4))
            R=[point() for i in range(n)];B=[point() for i in range(n)]
            test([[metric(r,b) for b in B] for r in R],2,1,'radicals')
    P=[[-1,-1,-1],[0,-1,0],[0,-1,0]]
    C=[[P[i%3][j%3] if i//3==j//3 else 50 for j in range(6)] for i in range(6)]
    sharp=solve(C,2,1)
    assert sharp['q']==2
    print(json.dumps(dict(counts=counts,active=active,example=witness,sharp6=sharp),indent=2))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    run()
