"""Stress the dynamic proof on a finite query universe; no Voronoi library required.
Each artificial unpruned list is a superset of the actual k lowest sites for the query.
Lists often contain additional sites chosen independently. This tests the combinatorial layer.
"""
from collections import Counter
from itertools import product
from heapq import heappush,heappop
from random import Random
import sys,json
sys.dont_write_bytecode=True

class Multi:
    def __init__(self,n,seed):
        self.n=n;self.rng=Random(seed)
        self.I=[0,0];self.bins=[{},{}];self.alive=[{},{}]
        self.dead=set();self.heap=[];self.serial=0;self.stats=Counter()
        self.cost=[[self.rng.randrange(5) for b in range(n)] for r in range(n)]
    def key(self,side,p,q):
        i,j=(q,p[0]) if side else (p[0],q)
        return self.cost[i][j]+p[1],p[0],p[2]
    def sub(self,a,C):
        H=set(C);blocks=[]
        levels=(len(H)-1).bit_length()+1
        for j in reversed(range(levels)):
            k=2**j
            if len(H)<2*k:
                raw=[set(H)]
            else:
                raw=[]
                for q in range(self.n):
                    A=sorted(H,key=lambda p:self.key(a,p,q))
                    v=self.rng.randrange(k,min(len(H),2*k+2)+1)
                    raw.append(set(A[:v]))
            data=Counter(p for L in raw for p in L)
            P=(4*levels*sum(data.values())+len(C)-1)//len(C)+1
            drop={p for p,w in data.items() if w>P}
            self.stats['prunings']+=len(drop)
            self.stats['tables']+=len(raw)
            H-=drop
            blocks.append((k,[[L-drop,0,False] for L in raw]))
        assert 4*len(H)>=3*len(C)
        return (H,blocks)
    def query(self,a,q):
        for B in self.bins[a].values():
            for A,layers in B:
                rows=layers[-1][1]
                members,marks,cleared=rows[0 if len(rows)==1 else q]
                if not cleared:
                    yield from (members&A)
    def insert(self,a,i,w):
        assert i not in self.alive[a]
        p=(i,w,self.serial);self.serial+=1;self.alive[a][i]=p
        self.add(a,p)
    def add(self,a,p):
        self.I[a]+=1;j=0;C={p}
        while j in self.bins[a]:
            for A,rows in self.bins[a].pop(j):
                assert C.isdisjoint(A)
                C.update(A)
            j+=1
        assert len(C)<=2**j
        self.stats['max_bin']=max(self.stats['max_bin'],j)
        self.stats['refresh_points']+=len(C)
        inputs=C.copy();B=[]
        while inputs:
            A,layers=self.sub(a,inputs)
            B.append((A,layers));inputs-=A
        self.bins[a][j]=B
        for x in C:
            for y in self.query(1-a,x[0]):
                r,b=(y,x) if a else (x,y)
                heappush(self.heap,(self.cost[r[0]][b[0]]+r[1]+b[1],r[0],b[0],r,b))
    def remove(self,a,i):
        p=self.alive[a].pop(i)
        self.dead.add(p);Q=set();hits=0
        for B in self.bins[a].values():
            for A,levels in B:
                A.discard(p)
                for k,tables in levels:
                    for L in tables:
                        if L[2] or p not in L[0]:continue
                        hits+=1;L[1]+=1
                        if L[1]>=max(1,k//2):
                            self.stats['purge']+=1
                            Q.update(A&L[0]);A.difference_update(L[0]);L[2]=True
        self.stats['marks']+=hits
        self.stats['reinsertions']+=len(Q)
        for x in sorted(Q):self.add(a,x)
    def verify(self):
        for a in range(2):
            allv=list(self.alive[a].values())
            assert sorted(allv)==sorted(p for B in self.bins[a].values() for A,_ in B for p in A)
            if allv:
                for q in range(self.n):
                    f=lambda p:self.key(a,p,q)
                    assert min(allv,key=f)==min(self.query(a,q),key=f)
                    self.stats['nearest_checks']+=1
        while self.heap and any(x in self.dead for x in self.heap[0][3:]):heappop(self.heap)
        if all(self.alive):
            truth=min((self.cost[i][j]+u[1]+v[1],i,j)
                    for i,u in self.alive[0].items() for j,v in self.alive[1].items())
            assert self.heap[0][:3]==truth
        else:assert not self.heap
        self.stats['pair_checks']+=1

def run(seed):
    s=Multi(128,seed)
    for i,a in product(range(s.n),range(2)):
        s.insert(a,i,-100 if i==0 else 0);s.verify()
    for a in (0,1):s.remove(a,0);s.verify()
    for _ in range(85):
        a=s.rng.randrange(2)
        if len(s.alive[a])==s.n or (s.alive[a] and s.rng.random()<.54):
            i=s.rng.choice(sorted(s.alive[a]));s.remove(a,i)
        else:
            i=s.rng.choice(sorted(set(range(s.n))-s.alive[a].keys()))
            s.insert(a,i,s.rng.randrange(-3,4))
        s.verify()
    for a in range(2):
        for i in sorted(s.alive[a]):s.remove(a,i);s.verify()
    assert s.stats['prunings'] and s.stats['reinsertions']
    assert sum(s.I)==s.serial+s.stats['reinsertions']
    s.stats['external_inserts']=s.serial
    return s.stats

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    print(json.dumps([run(x) for x in (7,37,706)],indent=2))

