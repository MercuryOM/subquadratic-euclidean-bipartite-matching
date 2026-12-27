"""Executable reference for the price theorem. Python 3.10+ stdlib.
Slow: scans, exact assignment via subset DP, Bellman-Ford, no fast oracles.
Rows and blues indexed from zero. None denotes an absent edge.
"""
from itertools import permutations
from collections import deque
from functools import lru_cache
from random import Random

def assignment(C):
    n=len(C)
    @lru_cache(None)
    def dp(S):
        i=S.bit_count()
        if i==n:return 0,()
        best=None
        for j in range(n):
            if (S>>j)&1 or C[i][j] is None:continue
            sub=dp(S|(1<<j))
            if sub is None: continue
            z=(C[i][j]+sub[0],(j,)+sub[1])
            if best is None or z[0]<best[0]:best=z
        return best
    out=dp(0)
    dp.cache_clear()
    return out

def bf(n,arcs):
    d=[0]*n
    for _ in range(n):
        new=d[:]
        for i,j,w in arcs:
            if new[j]>d[i]+w:new[j]=d[i]+w
        if d==new:return d
        d=new
    raise AssertionError("negative cycle")

def generate(C,T,seedset):
    n=len(C)
    P={(i,i) for i in range(n)}|set(seedset)
    F=[];witness=[];Vs=[]
    for _ in range(T):
        S=[[C[i][j] if (i,j) in P else None for j in range(n)] for i in range(n)]
        _,M=assignment(S)
        arc=[(i,n+j,C[i][j]) for i,j in sorted(P)]+[(n+j,i,-C[i][j]) for i,j in enumerate(M)]
        f=[-d for d in bf(2*n,arc)]
        V={(i,j) for i in range(n) for j in range(n) if f[i]-f[n+j]>C[i][j]}
        assert not (P & V)
        assert all(f[i]-f[n+j]==C[i][j] for i,j in enumerate(M))
        P.update(V); F.append(f);witness.append(M);Vs.append(V)
    return F,witness,Vs

def balance(F,n):
    T=len(F)
    quota=[n//T+(j<n%T) for j in range(T)]
    owners=[[] for _ in range(T)]
    def arcs():
        return [(t,j,F[j][n+b]-F[t][n+b],b)
                for t in range(T) for b in owners[t] for j in range(T) if j!=t]
    for b in range(n):
        E=arcs()
        # lexicographic tiebreak on number of group transfers
        path=[(f[n+b],0,[(t,b)]) for t,f in enumerate(F)]
        for _ in range(T-1):
            old=path[:]
            for t,j,w,x in E:
                z,k,L=old[t]
                cand=(z+w,k+1,L+[(j,x)])
                if cand[:2]<path[j][:2]:path[j]=cand
        _,_,L=min(path[t] for t in range(T) if len(owners[t])<quota[t])
        assert len(set(t for t,x in L))==len(L)
        for a in range(len(L)-1):owners[L[a][0]].remove(L[a+1][1])
        for t,x in L:owners[t].append(x)
        assert all(len(owners[t])<=quota[t] for t in range(T))
    z=bf(T,[(j,t,w) for t,j,w,x in arcs()])
    G=[[x+z[t] for x in f] for t,f in enumerate(F)]
    assert sorted(sum(owners,[]))==list(range(n))
    assert all(G[t][n+b]==min(g[n+b] for g in G) for t in range(T) for b in owners[t])
    return G,owners

def cover(n,W):
    # exact arbitrary-cardinality max profit via zero padding
    _,P=assignment([[-W.get((i,j),0) for j in range(n)] for i in range(n)])
    X={i:j for i,j in enumerate(P) if (i,j) in W}
    o=2*n
    E=[(i,n+j,-w) for (i,j),w in W.items()]+[(n+j,i,W[i,j]) for i,j in X.items()]
    for i in range(n):
        E.extend([(i,o,0),(o,n+i,0)])
        if i not in X:E.append((o,i,0))
        if i not in X.values():E.append((n+i,o,0))
    f=bf(o+1,E)
    d=[f[i]-f[o] for i in range(n)]
    e=[f[o]-f[n+j] for j in range(n)]
    assert min(d+e)>=0 and sum(d)+sum(e)==sum(W[i,j] for i,j in X.items())
    return X,d,e

def fill(C,M,y):
    # tight augmenting paths until none exists
    n=len(C)
    while True:
        inv={j:i for i,j in M.items()}
        A=set(range(n))-M.keys()
        Q=deque(sorted(A));Y={}
        found=None
        while Q and found is None:
            i=Q.popleft()
            for j in range(n):
                if j in Y or y[i]-y[n+j]!=C[i][j]:continue
                Y[j]=i
                if j not in inv:
                    found=j;break
                if inv[j] not in A:
                    A.add(inv[j]);Q.append(inv[j])
        if found is None:
            return [int(i not in A) for i in range(n)]+[int(j not in Y) for j in range(n)]
        while found is not None:
            i=Y[found]
            found,M[i]=M.get(i),found

def repair(C,M,y):
    n=len(C)
    for r in range(n):
        if r in M:continue
        inv={j:i for i,j in M.items()}
        A={r};Y={}
        while True:
            step,i,j=min((C[i][j]-y[i]+y[n+j],i,j) for i in A for j in range(n) if j not in Y)
            assert step>=0
            for a in A:y[a]+=step
            for b in Y:y[n+b]+=step
            Y[j]=i
            if j not in inv:break
            A.add(inv[j])
        while j is not None:
            i=Y[j];j,M[i]=M.get(i),j
    assert len(M)==len(set(M.values()))==n
    assert all(y[i]-y[n+j]<=C[i][j] for i in range(n) for j in range(n))
    assert all(y[i]-y[n+j]==C[i][j] for i,j in M.items())
    return tuple(M[i] for i in range(n))

def core(C,F,proposals,V,w,owners=None):
    T=len(F);n=len(C)
    U=[sorted(f[i] for f in F)[w] for i in range(n)]
    L=[min(f[n+j] for f in F) for j in range(n)]
    E=set().union(*V)
    if owners is None:E=set((i,j) for i in range(n) for j in range(n))
    else:
        for i in range(n):
            for t in range(T):
                if F[t][i]<U[i]:E.update((i,j) for j in owners[t])
    profit={(i,j):U[i]-L[j]-C[i][j] for i,j in E if U[i]-L[j]>C[i][j]}
    assert len(profit)==sum(U[i]-L[j]>C[i][j] for i in range(n) for j in range(n))
    if owners is not None:assert len(E)<=sum(map(len,V))+n*w*((n+T-1)//T)
    M,d,e=cover(n,profit)
    y=[x-p for x,p in zip(U,d)]+[x+p for x,p in zip(L,e)]
    assert all(y[i]-y[n+j]<=C[i][j] for i in range(n) for j in range(n))
    before=len(M)
    z=fill(C,M,y);q=n-len(M)
    I=[[int(f[i]>y[i] or (f[i]==y[i] and z[i])) for i in range(2*n)] for f in F]
    H=[sum(s) for s in zip(*I)]
    assert all(I[t][i]>=I[t][n+j] and F[t][i]-F[t][n+j]==C[i][j] for t in range(T) for i,j in enumerate(proposals[t]))
    h=max(sum((i,j) in a for a in V) for i in range(n) for j in range(n))
    assert all(H[i]-H[n+j]<=h for i,j in M.items())
    assert all(H[i]<=T-w-1 for i in range(n) if i not in M)
    assert all(H[n+j]==T for j in range(n) if j not in M.values())
    assert 0<=sum(H[:n])-sum(H[n:])<=h*(n-q)-q*(w+1)
    P=repair(C,M,y)
    assert sum(C[i][j] for i,j in enumerate(P))==min(sum(C[i][j] for i,j in enumerate(p)) for p in permutations(range(n)))
    return dict(q=q,m=len(profit),tight_added=n-q-before,perm=P,h=h)

def solve(C,T,w,sample=()):
    F,P,V=generate(C,T,sample)
    F,owners=balance(F,len(C))
    return core(C,F,P,V,w,owners)
