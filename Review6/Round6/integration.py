"""Exact end-to-end micro reference. All prices come from slot matching or quota potentials.
The geometry and the final certificate use scans in this small implementation.
"""
from slots import Graph,distances,stats,root
from reference4 import Whole,Index,Weights
from reference import fill,repair
import sys,random,itertools,json
from collections import Counter
sys.path.insert(0,str(root/'Round1'))
from check import metric
rng=random.Random(4627377)
events=Counter()

def explicit(c,F,H,rng):
    n=len(c)
    I=range(n);D=Graph(n);E=[]
    for i,j in sorted(F):
        D.edge(i,j,c[i][j]);E.append((i,n+j,c[i][j]))
    for k,(U,B) in enumerate(H):
        D.block(U,[(j,-B[j]) for j in I])
        for i in I:
            E.extend(((i,2*n+k,U[i]),(2*n+k,n+i,-B[i])))
    M,price=D.solve()
    a=[]
    for i,j in enumerate(M):
        v=[U[i]-B[j] for U,B in H]
        if (i,j) in F:v.append(c[i][j])
        a.append(min(v));E.append((n+j,i,-a[-1]))
    assert sum(a)==price
    y=[-z for z in distances(2*n+len(H),E,rng)][:2*n]
    assert sum(y[:n])-sum(y[n:])==price
    assert all(y[i]-y[n+j]==a[i] for i,j in enumerate(M))
    assert all(y[i]-y[n+j]<=c[i][j] for i,j in F)
    assert all(max(y[i]-U[i] for i in I)<=min(y[n+j]-B[j] for j in I) for U,B in H)
    events['explicit_graphs']+=1
    events['with_hubs']+=int(bool(H))
    return M,y

def quotas(F,n):
    # Successive routing on groups. Scans stand in for the heaps of F13.
    m=len(F);J=range(m)
    owner=[[] for _ in J];cap=[n//m+int(j<n%m) for j in J]
    pi=[0]*m
    for b in range(n):
        src=max(pi[j]-F[j][n+b] for j in J)
        d=[src+F[j][n+b]-pi[j] for j in J]
        pred=[(-1,b) for _ in J]
        fixed=set()
        while len(fixed)<m:
            a=min((j for j in J if j not in fixed),key=lambda j:d[j])
            fixed.add(a)
            for j in J:
                if j in fixed:continue
                for u in owner[a]:
                    z=F[j][n+u]-F[a][n+u]+pi[a]-pi[j]
                    assert z>=0
                    if d[a]+z<d[j]:pred[j]=(a,u);d[j]=d[a]+z
        pi=[d[j]-src+pi[j] for j in J]
        a=min((j for j in J if len(owner[j])<cap[j]),key=lambda j:pi[j])
        while a!=-1:
            j,u=pred[a];owner[a].append(u)
            if j!=-1:
                owner[j].remove(u);events['quota_moves']+=1
            a=j
        assert all(F[j][n+u]-pi[j]>=F[a][n+u]-pi[a] for a in J for u in owner[a] for j in J)
    return [[v-pi[j] for v in F[j]] for j in J],owner

def cert(c,M,y):
    n=len(c)
    return sorted(M)==list(range(n)) and all(y[i]-y[n+j]==c[i][j] and
        y[i]==min(c[i][k]+y[n+k] for k in range(n)) for i,j in enumerate(M))

def solve(c,depth=2,T=3,w=1):
    n=len(c);I=range(n);pairs=list(itertools.product(I,repeat=2))
    def rec(H,P):
        C=[[min([c[i][j]]+[U[i]-B[j] for U,B in H]) for j in I] for i in I]
        covered={P.pair(k) for k in range(P.total)}
        assert all((i,j) in covered or any(c[i][j]>=u[i]-b[j] for u,b in H) for i,j in pairs)
        if len(H)>=depth or not P.total:return explicit(c,covered,H,rng)
        W=Weights(P.total);Fs=[];Vs=[];Ms=[]
        for t in range(T):
            for rep in range(100):
                # Artificially small draws create nontrivial violations and rejected samples.
                s=1+t%2 if rep<4 else 2*P.total+1
                S={P.pair(W.select(rng.randrange(W.total()))) for _ in range(s)}|{(i,i) for i in I}
                m,f=explicit(c,S,H,rng)
                V={(i,j) for i,j in pairs if f[i]-f[n+j]>c[i][j]}
                assert V<=covered and not V&S
                assert all(f[i]-f[n+j]>=C[i][j] for i,j in enumerate(m))
                if sum(W.weight(P.number(*p)) for p in V)<=max(n,P.total//2):break
                events['reject']+=1
            else:raise AssertionError('diagnostic retry cap')
            events['strict_witness']+=sum(f[i]-f[n+j]>C[i][j] for i,j in enumerate(m))
            for p in V:W.double(P.number(*p))
            Ms.append(m);Fs.append(f);Vs.append(V)
        h=max(sum(p in V for V in Vs) for p in pairs)
        G,owners=quotas(Fs,n)
        U=[sorted(f[i] for f in G)[w] for i in I]
        B=[min(f[n+j] for f in G) for j in I]
        M,y=rec(H+[(U,B)],Index(G,U,owners,Vs))
        X={i:j for i,j in enumerate(M) if y[i]-y[n+j]==C[i][j]}
        if len(X)==n:return M,y
        shift=max(y[i]-U[i] for i in I)
        assert shift==min(y[n+j]-B[j] for j in I)
        y=[z-shift for z in y]
        q=n-len(X);events['deleted']+=q
        fill(C,X,y)
        events['tight_restored']+=q-(n-len(X))
        events['paid_restored']+=n-len(X)
        assert (n-len(X))*(w+1)<=len(X)*h
        return repair(C,X,y),y
    M,y=rec([],Whole(n))
    assert cert(c,M,y)
    assert sum(c[i][j] for i,j in enumerate(M))==min(sum(c[i][j] for i,j in enumerate(P)) for P in itertools.permutations(I))
    bad=list(y);bad[0]+=1
    assert not cert(c,M,bad)
    events['wrong_certificate_rejected']+=1

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    for z in itertools.product((-1,0,1),repeat=4):
        solve([z[:2],z[2:]],2,2);events['signed2']+=1
    for n in (3,4,5):
        for _ in range(12):
            solve([[rng.randint(-20,20) for j in range(n)] for i in range(n)],3,3)
            events['random_integer']+=1
    for n in (3,4):
        for _ in range(3):
            P=[(rng.randrange(5),rng.randrange(5)) for _ in range(2*n)]
            solve([[metric(x,y) for y in P[n:]] for x in P[:n]],2,3)
            events['radical']+=1
    assert all(events[k]>0 for k in ('strict_witness','quota_moves','tight_restored','paid_restored','reject'))
    assert events['explicit_graphs']==stats['certified_distances']
    print(json.dumps(dict(events=events,slots=stats),indent=2))

