"""Rational positions and exact radical checks for the unperturbed family in limits.md."""
from fractions import Fraction
from pathlib import Path
import sys,json
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check import root,R
from collections import Counter

def experiment(w,T):
    k=w+1
    assert w>0 and T>=k+1 and T%w==0
    R0=100*(k+1)**2
    d=Fraction(1,10*R0)
    n1=T*(k+1)
    a=n1*w//T
    n=2*n1
    owners=Counter()
    m=free=viol=0
    coordinates=set()
    def point(x,y):
        assert (x,y) not in coordinates
        coordinates.add((x,y))
    def group(z,micro):
        nonlocal m,free,viol
        off=z*10*R0
        if micro:
            l=k+1
            for j in range(l):
                point(off-(1 if j else R0),j)
                point(off+(1 if j else R0),j)
            C=[[root(((1 if i else R0)+(1 if j else R0))**2+(i-j)**2) for j in range(l)] for i in range(l)]
            pr=[R(R0-d)]+[R(1)]*k
            pb=[-x for x in pr]
            true=pr[:];true[0]+=2*d
            own=[(z+k)%T]+[(z+i)%T for i in range(k)]
        else:
            l=a
            for j in range(l):
                point(off,Fraction(j+1,a))
                point(off+1,Fraction(j+1,a))
            C=[[R({q:h/a for q,h in root(a*a+(i-j)**2).v.items()}) for j in range(l)] for i in range(l)]
            pr=[R(1)]*l;pb=[R(0)]*l
            true=pr
            own=[(z-T)*w+i%w for i in range(l)]
        owners.update(own)
        rows=[];cols=[]
        for t in range(T):
            x,y=pr[:],pb[:]
            M=list(range(l))
            expected=set()
            if micro:
                if t in own[1:]:
                    i=own.index(t)
                    h=C[i][0]-pr[i]+pb[0]
                    assert R(2*d)<h<Fraction(1,10)
                    x[i]+=h;y[i]-=h;M[0],M[i]=i,0
                    expected={(i,i)}
                else:x[0]+=2*d
            elif t in own:
                x=[r-1 for r in x];y=[b-1 for b in y]
            assert all(x[i]-y[j]==C[i][j] for i,j in enumerate(M))
            V={(i,j) for i in range(l) for j in range(l) if x[i]-y[j]>C[i][j]}
            assert V==expected
            viol+=len(V)
            rows.append(x);cols.append(y)
        U=[sorted(x[i] for x in rows)[w] for i in range(l)]
        L=[min(y[j] for y in cols) for j in range(l)]
        assert all(cols[t][j]==L[j] for j,t in enumerate(own))
        # The horizontal separation lower bound is 8 R0 for different groups.
        assert all(-2*R0<v<2*R0 for row in rows+cols+[true,pb] for v in row)
        for i in range(l):
            for j in range(l):
                assert true[i]-pb[j]<=C[i][j]
                assert (true[i]-pb[j]==C[i][j])==(i==j)
                p=U[i]-L[j]-C[i][j]
                if micro:
                    assert (p>0)==(i==j and i>0)
                    if i==j==0:assert p==-2*d
                else:
                    assert p>0 and p<=1 and (p==1)==(i==j)
                m+=int(p>0)
        free+=int(micro)
    for z in range(T+T//w):group(z,z<T)
    assert len(coordinates)==2*n
    assert len(owners)==T and all(v*T==n for v in owners.values())
    assert viol==T*k
    assert m==n*n*w//(4*T)+T*k
    assert free*2*(w+2)==n
    assert free*(w+1)==n1-free
    return dict(w=w,T=T,n=n,strict_positives=m,deficiency=free,violations=viol)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps([experiment(w,t) for w,t in [(1,3),(2,4),(3,6),(4,8)]],indent=2))
