"""Slow exact checks of the recursive reduction. Never times the fast data structures.
The micro tests use smaller sampling parameters to exercise the difficult branches.
"""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'Round3'))
from reference import assignment,bf,balance,fill,repair
from collections import Counter
import random

class Index:
    """Disjoint concatenation of (row, owner group) lists and singletons."""
    def __init__(self,G,U,owners,Vs):
        n=len(U)
        self.n=n
        self.blocks=[]
        self.pos={}
        self.inv={}
        self.total=0
        for t,cols in enumerate(owners):
            for k,j in enumerate(cols): self.inv[j]=(t,k)
        for i in range(n):
            for t,cols in enumerate(owners):
                if cols and G[t][i]<U[i]:
                    self.pos[i,t]=self.total
                    self.blocks.append((self.total,i,cols))
                    self.total+=len(cols)
        self.exceptions={}
        for i,j in sorted(set().union(*Vs)):
            if (i,self.inv[j][0]) not in self.pos:
                self.exceptions[i,j]=self.total
                self.blocks.append((self.total,i,[j]))
                self.total+=1
    def number(self,i,j):
        t,k=self.inv[j]
        if (i,t) in self.pos:return self.pos[i,t]+k
        return self.exceptions[i,j]
    def pair(self,x):
        assert 0<=x<self.total
        lo=0;hi=len(self.blocks)
        while lo+1<hi:
            mid=(lo+hi)//2
            if self.blocks[mid][0]<=x:lo=mid
            else:hi=mid
        a,r,cols=self.blocks[lo]
        return r,cols[x-a]

class Whole:
    def __init__(self,n):self.n=n;self.total=n*n
    def number(self,i,j):return self.n*i+j
    def pair(self,x):return divmod(x,self.n)

class Weights:
    def __init__(self,n):
        self.n=n;self.extra=Counter()
    def weight(self,x):return self.extra[x,x+1]+1
    def double(self,x):
        w=self.weight(x);a,b=0,self.n
        while True:
            self.extra[a,b]+=w
            if b==a+1:return
            m=(a+b)//2
            if x<m:b=m
            else:a=m
    def total(self):return self.n+self.extra[0,self.n]
    def select(self,z):
        a,b=0,self.n
        while b-a>1:
            m=(a+b)//2
            left=m-a+self.extra[a,m]
            if z<left:b=m
            else:z-=left;a=m
        return a

def exact(C):
    n=len(C);cost,P=assignment(C)
    A=[(i,n+j,C[i][j]) for i in range(n) for j in range(n) if C[i][j] is not None]
    A.extend((n+j,i,-C[i][j]) for i,j in enumerate(P))
    y=[-u for u in bf(n*2,A)]
    assert sum(y[:n])-sum(y[n:])==cost
    return P,y

def solve(c,rng,stats,depth=3,T=3,w=1):
    n=len(c);pairs=[(i,j) for i in range(n) for j in range(n)]
    def rec(K,P,d):
        C=[[c[i][j] if K is None else min(c[i][j],K[i][j]) for j in range(n)] for i in range(n)]
        def restrict(S):
            return [[c0 if (i,j) in S else (None if K is None else K[i][j])
                      for j,c0 in enumerate(row)] for i,row in enumerate(C)]
        # Explicit materialization below only for auditing invariants at small n.
        S0={P.pair(x) for x in range(P.total)}
        assert len(S0)==P.total and all(P.pair(P.number(*e))==e for e in S0)
        assert restrict(S0)==C
        if not d or not P.total:
            return exact(restrict(S0))
        F=[];Ms=[];Vs=[];W=Weights(P.total)
        limit=max(n,P.total//2)
        for t in range(T):
            attempt=0
            while True:
                # Force repeated violations and failed draws to occur in micro tests.
                sample_size=1+t%2 if attempt<6 else 2*P.total+1
                S={P.pair(W.select(rng.randrange(W.total()))) for _ in range(sample_size)}
                S.update((i,i) for i in range(n))
                M,y=exact(restrict(S))
                V={(i,j) for i,j in pairs if y[i]-y[n+j]>c[i][j]}
                assert V<=S0 and not V&S
                assert V=={(i,j) for i,j in pairs if y[i]-y[n+j]>C[i][j]}
                if sum(W.weight(P.number(*e)) for e in V)<=limit:break
                attempt+=1;stats['retries']+=1
                assert attempt<100
            for i,j in enumerate(M):
                assert y[i]-y[n+j]>=C[i][j]
                stats['strict_witness_edges']+=int(y[i]-y[n+j]>C[i][j])
            F.append(y);Ms.append(M);Vs.append(V)
            for e in V:W.double(P.number(*e))
            assert W.total()<=P.total+(t+1)*limit
            for e in S0:assert W.weight(P.number(*e))==2**sum(e in Q for Q in Vs)
        h=max(sum(e in V for V in Vs) for e in pairs)
        stats['repeated']+=int(h>=2)
        G,owners=balance(F,n)
        U=[sorted(g[i] for g in G)[w] for i in range(n)]
        B=[min(g[n+j] for g in G) for j in range(n)]
        P2=Index(G,U,owners,Vs)
        assert P2.total<=sum(map(len,Vs))+n*w*((n+T-1)//T)
        K2=[[U[i]-B[j] if K is None else min(K[i][j],U[i]-B[j]) for j in range(n)] for i in range(n)]
        M,y=rec(K2,P2,d-1)
        assert all(y[i]-y[n+j]<=C[i][j] and y[i]-y[n+j]<=U[i]-B[j] for i,j in pairs)
        X={i:j for i,j in enumerate(M) if y[i]-y[n+j]==C[i][j]}
        stats['returns']+=1
        if len(X)==n:return M,y
        off=max(y[i]-U[i] for i in range(n))
        assert off==min(y[n+j]-B[j] for j in range(n))
        y=[a-off for a in y]
        before=len(X)
        z=fill(C,X,y)
        stats['deleted_pairs']+=n-before
        stats['tight_added']+=len(X)-before
        q=n-len(X)
        stats['repair']+=q
        stats['max_q']=max(stats['max_q'],q)
        H=[0]*(2*n)
        for t,g in enumerate(G):
            I=[int(g[i]>y[i] or (g[i]==y[i] and z[i])) for i in range(2*n)]
            assert all(I[i]>=I[n+j] for i,j in enumerate(Ms[t]))
            H=[a+b for a,b in zip(H,I)]
        assert all(H[i]-H[n+j]<=h for i,j in X.items())
        assert all(H[i]<=T-w-1 for i in range(n) if i not in X)
        assert all(H[n+j]==T for j in range(n) if j not in X.values())
        assert 0<=sum(H[:n])-sum(H[n:])<=h*len(X)-q*(w+1)
        return repair(C,X,y),y
    M,y=rec(None,Whole(n),depth)
    assert sorted(M)==list(range(n)) and all(y[i]-y[n+j]<=c[i][j] for i,j in pairs)
    assert all(y[i]-y[n+j]==c[i][j] for i,j in enumerate(M))
    return M,y
