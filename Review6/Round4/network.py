"""Build the actual unit-port networks, solve small instances, and check the projected certificates.
The solver below takes polynomial time in the expanded graph. No asymptotic reliance on tests.
"""
import sys,random,json,itertools
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'Round3'))
from reference import bf
from collections import Counter

class Graph:
    def __init__(self,n):
        self.n=n;self.count=n;self.E={}
    def edge(self,i,j,v=0):
        assert (i,j) not in self.E
        self.E[i,j]=v
    def wire(self):
        i=self.count;self.count+=1
        self.edge(i,i)
        return i
    def net(self,k):
        if k==1:
            x=self.wire()
            return [x],[x]
        h=k//2
        u,v=self.net(h);p,q=self.net(h)
        A=[self.wire() for _ in range(k)]
        B=[self.wire() for _ in range(k)]
        for i in range(k):
            self.edge(A[i],u[i//2]);self.edge(A[i],p[i//2])
            self.edge(v[i//2],B[i]);self.edge(q[i//2],B[i])
        return A,B
    def block(self,X,Y):
        n=self.n
        A,B=self.net(1<<(n-1).bit_length())
        for i,x in enumerate(X):self.edge(i,A[i],x)
        for j,(b,y) in enumerate(Y):self.edge(B[j],b,y)
    def solve(self):
        # Min-cost injection of the first i input rows, extended by a shortest alternating path.
        N=self.count
        adj=[[] for _ in range(N)]
        for (u,v),c in self.E.items():adj[u].append((v,c))
        P={};rev={}
        for i in range(N):
            d={i:0};g={};prev={}
            for _ in range(i+1):
                change=False
                for u in list(d):
                    for v,c in adj[u]:
                        z=d[u]+c
                        if v in g and z>=g[v]:continue
                        g[v]=z;prev[v]=u
                        if v in rev:
                            a=rev[v];z-=self.E[a,v]
                            if a not in d or z<d[a]:d[a]=z;change=True
                if not change:break
            _,j=min((v,j) for j,v in g.items() if j not in rev)
            while j is not None:
                u=prev[j];rev[j]=u;j,P[u]=P.get(u),j
            assert len(P)==len(set(P.values()))==i+1
        out=[];used=set()
        for i in range(self.n):
            j=P[i]
            while j>=self.n:
                assert j not in used
                used.add(j);j=P[j]
            out.append(j)
        assert sorted(out)==list(range(self.n))
        assert all(P[i]==i for i in range(self.n,N) if i not in used)
        return out,sum(self.E[e] for e in P.items())

def check(n,rng):
    idx=range(n)
    def rnd():return rng.randint(-4,4)
    F={(i,j):rnd() for i in idx for j in idx if i==j or rng.randrange(3)==0}
    H=[([rnd() for _ in idx],[rnd() for _ in idx]) for _ in range(rng.randrange(4))]
    G=Graph(n)
    arcs=[]
    for (i,j),v in F.items():
        G.edge(i,j,v);arcs.append((i,n+j,v))
    for h,(A,B) in enumerate(H):
        G.block(A,[(j,-B[j]) for j in idx])
        arcs.extend((i,2*n+h,A[i]) for i in idx)
        arcs.extend((2*n+h,n+j,-B[j]) for j in idx)
    D={}
    for i in idx:
        for j in idx:
            values=[A[i]-B[j] for A,B in H]
            if (i,j) in F:values.append(F[i,j])
            if values:D[i,j]=min(values)
    M,cost=G.solve()
    assert cost==sum(D[i,j] for i,j in enumerate(M))
    assert cost==min(sum(D[i,j] for i,j in enumerate(Q)) for Q in itertools.permutations(idx)
                    if all((i,j) in D for i,j in enumerate(Q)))
    arcs.extend((n+j,i,-D[i,j]) for i,j in enumerate(M))
    f=[-v for v in bf(2*n+len(H),arcs)]
    assert all(f[i]-f[n+j]<=v for (i,j),v in D.items())
    assert all(f[i]-f[n+j]==D[i,j] for i,j in enumerate(M))
    assert cost==sum(f[:n])-sum(f[n:2*n])
    T=rng.randint(1,n+1)
    quota=[n//T+(t<n%T) for t in range(T)]
    P=[[rnd() for i in idx] for t in range(T)]
    groups=[t for t in range(T) for _ in range(quota[t])]
    K=Graph(n)
    for t in range(T):
        K.block(P[t],[(j,0) for j in idx if groups[j]==t])
    M,value=K.solve()
    owner=[groups[j] for j in M]
    assert all(owner.count(t)==quota[t] for t in range(T))
    assert value==min(sum(P[groups[j]][i] for i,j in enumerate(Q)) for Q in itertools.permutations(idx))
    z=bf(T,[(j,t,P[j][b]-P[t][b]) for b,t in enumerate(owner) for j in range(T)])
    assert all(P[t][b]+z[t]==min(P[j][b]+z[j] for j in range(T)) for b,t in enumerate(owner))
    return max(G.count,K.count),len(H),T>n

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    rng=random.Random(2828)
    stats=Counter()
    for n in range(1,7):
        for _ in range(15):
            size,d,empty=check(n,rng)
            stats['expanded_instances']+=2
            stats['max_expanded_side']=max(stats['max_expanded_side'],size)
            stats['additive_layers_'+str(d)]+=1
            stats['with_empty_quota']+=int(empty)
    print(json.dumps(stats,indent=2))
