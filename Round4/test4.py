from reference4 import *
from itertools import product,permutations
import json
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check import metric

def run():
    rng=random.Random(737704)
    stats=Counter();count=Counter();sample=None
    def test(C,kind,T=3,w=1,depth=3):
        nonlocal sample
        n=len(C)
        prev=stats['strict_witness_edges']
        M,y=solve(C,rng,stats,depth,T,w)
        optimum=min(sum(C[i][j] for i,j in enumerate(Q)) for Q in permutations(range(n)))
        assert optimum==sum(y[:n])-sum(y[n:])
        count[kind]+=1
        if stats['strict_witness_edges']>prev and sample is None:
            sample=dict(C=C,permutation=M,optimal_cost=optimum)
    for z in product((0,1),repeat=9):
        test([z[i:i+3] for i in (0,3,6)],'binary3')
    for z in product((-1,0,1),repeat=9):
        test([z[i:i+3] for i in (0,3,6)],'signed3')
    for n in range(4,8):
        for _ in range(60):
            T=rng.randrange(2,n+1)
            test([[rng.randrange(-30,31) for i in range(n)] for j in range(n)],'random',T,rng.randrange(1,T),4)
    for n in (3,4,5):
        for _ in range(8):
            P=[(rng.randrange(5),rng.randrange(5)) for i in range(2*n)]
            test([[metric(r,b) for b in P[n:]] for r in P[:n]],'radical')
    assert all(stats[k]>0 for k in ['strict_witness_edges','repeated','repair','retries'])
    print(json.dumps(dict(counts=count,stats=stats,example=sample),indent=2))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    run()
