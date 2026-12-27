"""Small exact audit. Python 3.10+, standard library, no floating point.
Deliberately materializes matrices and uses slow reference solvers.
Run from this directory: python -B check.py
"""
import itertools as it
import math
import random
import json
from fractions import Fraction as Q
from functools import lru_cache, total_ordering

@total_ordering
class R:
    # finite rational linear combination of square roots of squarefree integers
    def __init__(self, z=0):
        self.v = {k:Q(x) for k,x in z.items() if x} if isinstance(z,dict) else ({1:Q(z)} if z else {})
    def __neg__(self):
        return R({k:-x for k,x in self.v.items()})
    def __add__(self,y):
        if not isinstance(y,R): y=R(y)
        v=dict(self.v)
        for k,x in y.v.items(): v[k]=v.get(k,0)+x
        return R(v)
    __radd__=__add__
    def __sub__(self,y): return self+(-y)
    def __rsub__(self,y): return -self+y
    def __eq__(self,y): return not (self-y).v
    def __lt__(self,y):
        v=(self-y).v
        if not v: return False
        if len(v)==1: return next(iter(v.values()))<0
        bits=12
        while True:
            lo=hi=Q(0)
            for k,x in v.items():
                a=math.isqrt(k<<(2*bits))
                lo+=x*(a+(x<0))
                hi+=x*(a+(x>0))
            if hi<0:return True
            if lo>0:return False
            bits*=2
    def __repr__(self): return str(sorted(self.v.items()))

@lru_cache(None)
def root(m):
    if not m:return R()
    a,d=1,2
    while d*d<=m:
        while m%(d*d)==0:
            m//=d*d
            a*=d
        d+=1
    return R({m:a})

def metric(r,b):
    x,y=r[0]-b[0],r[1]-b[1]
    return root(x*x+y*y)

def dirs(k):
    # rational unit directions with t=j/k, rotations by quarter turns
    ds=[]
    for j in range(k):
        x,y=Q(k*k-j*j,k*k+j*j),Q(2*k*j,k*k+j*j)
        for _ in range(4):
            ds.append((x,y))
            x,y=-y,x
    return ds

def hung(c,init=None):
    # scan-based cut updates, with any tight partial matching as a seed
    n=len(c)
    if init is None:
        a=[min(row) for row in c]
        b=[R()]*n
        M={}
    else: a,b,M=init
    def valid():
        assert len(set(M.values()))==len(M)
        assert all(a[i]+b[j]<=c[i][j] for i in range(n) for j in range(n))
        assert all(a[i]+b[j]==c[i][j] for i,j in M.items())
    valid()
    for s in range(n):
        if s in M:continue
        inv={j:i for i,j in M.items()}
        X,Y={s},{}
        while True:
            gap,i,j=min((c[i][j]-a[i]-b[j],i,j) for i in X for j in range(n) if j not in Y)
            assert gap>=0
            for h in X:a[h]+=gap
            for h in Y:b[h]-=gap
            Y[j]=i
            if j not in inv:break
            X.add(inv[j])
        while True:
            i=Y[j]
            old=M.get(i)
            M[i]=j
            if old is None: break
            j=old
        valid()
    assert sum(a)+sum(b)==sum(c[i][j] for i,j in M.items())
    return a,b,M

def brute(c):
    return min(sum(c[i][j] for i,j in enumerate(p)) for p in it.permutations(range(len(c))))

def run(P,B,k,t):
    n=len(P)
    c=[[metric(r,b) for b in B] for r in P]
    U=dirs(k)
    H=[[R(max(u*(b[0]-r[0])+v*(b[1]-r[1]) for u,v in U)) for b in B] for r in P]
    a,b,M=hung(H)
    opt0=sum(a)+sum(b)
    bound=sum(c[i][j] for i,j in M.items())-opt0
    assert bound>=0
    near={(i,j) for i in range(n) for j in range(n) if H[i][j]-a[i]-b[j]<=t}
    mix=[[c[i][j] if (i,j) in near else H[i][j] for j in range(n)] for i in range(n)]
    u,v,N=hung(mix)
    inc=sum(u)+sum(v)-opt0
    F={i:j for i,j in N.items() if mix[i][j]==c[i][j]}
    q=n-len(F)
    assert 0<=inc<=bound
    if q: assert sum([t]*q)<inc
    x,y,out=hung(c,(u,v,F))
    assert sum(x)+sum(y)==brute(c)
    return q,len(near)

def check_switches():
    # independently enumerate routable permutations of a Beneš network for m=1,2,4,8
    def routes(n):
        if n==1:return {(0,)}
        S=routes(n//2)
        def layer(v,m):
            return tuple(v[i^((m>>(i//2))&1)] for i in range(n))
        out=set()
        for a,b in it.product(S,repeat=2):
            for m in range(1<<(n//2)):
                v=layer(tuple(range(n)),m)
                w=tuple(v[2*(b if i%2 else a)[i//2]+i%2] for i in range(n))
                for t in range(1<<(n//2)):out.add(layer(w,t))
        assert len(out)==math.factorial(n)
        return out
    return len(routes(8))

def check_flat():
    # a collinear row order is not a free solution of an almost parallel problem
    P=[(0,0),(0,10)]
    B=[(10,20),(11,21)]
    assert metric(P[0],B[0])+metric(P[1],B[1])>metric(P[0],B[1])+metric(P[1],B[0])
    # search for an exact strict order reversal for squared vs ordinary
    U=list(it.product(range(4),repeat=2))
    for p,q,r,s in it.permutations(U,4):
        d=lambda a,b:sum((x-y)**2 for x,y in zip(a,b))
        if d(p,r)+d(q,s)>d(q,r)+d(p,s) and metric(p,r)+metric(q,s)<metric(q,r)+metric(p,s):
            return [p,q,r,s]
    raise AssertionError

def stress(n,k):
    # Two curved chains with distinct directions within each row.
    P=[(1+z*z,(1+z*z)*z) for z in [Q(i,n) for i in range(n)]]
    h=Q(1,2**20*n**4)
    B=[(h*z*z/4,h*z) for z in [Q(j,n) for j in range(n)]]
    U=dirs(k)
    H=[[R(max(x*(b[0]-r[0])+y*(b[1]-r[1]) for x,y in U)) for b in B] for r in P]
    a,b,M=hung(H)
    s=max(H[i][j]-a[i]-b[j] for i in range(n) for j in range(n))
    assert s<=4*h
    assert sum(1 for i in range(n) for j in range(n) if H[i][j]-a[i]-b[j]<=4*h)==n*n
    return dict(n=n,directions=len(U),max_slack=str(s.v.get(1,0)),near=n*n)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('do not disable assertions')
    rng=random.Random(7377)
    stats={'runs':0,'positive_repair':0,'max_repair':0,'total_repair':0,'max_n':0}
    def test(P,B,k,t):
        q,_=run(P,B,k,Q(t))
        stats['runs']+=1
        stats['positive_repair']+=int(q>0)
        stats['max_repair']=max(stats['max_repair'],q)
        stats['total_repair']+=q
        stats['max_n']=max(stats['max_n'],len(B))
    U=[(0,0),(1,0),(0,1),(1,1)]
    L=list(it.combinations_with_replacement(U,3))
    for P,B in it.product(L,repeat=2):test(P,B,1,0)
    for n in range(1,7):
        for z in range(28 if n<6 else 6):
            f=lambda:[(rng.randrange(-4,5),rng.randrange(-4,5)) for _ in range(n)]
            test(f(),f(),1+z%3,[0,Q(1,25),Q(1,4),2][z%4])
    test([(0,0),(0,10)],[(10,20),(11,21)],1,0)
    test([(0,0)]*4,[(0,0)]*4,1,0)
    test([(x,y) for x in (0,20,40) for y in (0,1)],
         [(x+i,j) for x in (0,20,40) for i,j in ((0,2),(3,3))],1,0)
    assert stats['max_repair']>=3
    print(json.dumps(dict(exact=stats,switch_permutations=check_switches(),square_reversal=check_flat(),
                          stress=[stress(s,1) for s in [16,32,64]]),indent=2))
