"""Round 6. Explicit source switches, slot paths and equality-reachability verification.
The finite reference only uses a slow perfect-assignment solver as its optimization primitive.
"""
import sys, random, itertools, json
from collections import Counter
from pathlib import Path
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'Round4'))
from network import Graph
from reference import bf # used only for the independent comparison after path verification
stats=Counter()

def acceptable(n,E,d):
    if len(d)!=n or any(v>0 for v in d):return False
    adj=[[] for i in range(n)]
    for a,b,w in E:
        if d[b]>d[a]+w:return False
        if d[b]==d[a]+w:adj[a].append(b)
    queue=[i for i,v in enumerate(d) if v==0]
    reached=set(queue)
    for a in queue:
        for b in adj[a]:
            if b not in reached:reached.add(b);queue.append(b)
    return len(reached)==n

def batch(n,E,A,T,Q):
    B=sorted(set(range(n))-set(A))
    q=min(Q,len(T))
    first={v:0 for v in B}
    for a,b,w in E:
        if a in A and b in first:first[b]=min(first[b],A[a]+w)
    slots={v:list(range(q*i,q*(i+1))) for i,v in enumerate(B)}
    K=len(B)*q
    F=Graph(K+len(T))
    ai,ao=F.net(1<<(K-1).bit_length())
    for h,t in enumerate(T):
        F.edge(K+h,ai[h])
        for i in slots[t]:F.edge(i,K+h)
    for v in B:
        for i in slots[v]:
            F.edge(ao[i],i,first[v])
            F.edge(i,i)
    for a,b,w in E:
        if a==b or a not in slots or b not in slots:continue
        for i in slots[a]:
            for j in slots[b]:
                if (i,j) not in F.E:F.edge(i,j,w)
                else:F.E[i,j]=min(w,F.E[i,j])
    out,cost=F.solve()
    stats['batches']+=1
    stats['max_side']=max(stats['max_side'],F.count)
    stats['expanded_edges']+=len(F.E)
    ans=A.copy();used=set();total=0
    for h in range(len(T)):
        j=out[K+h]
        assert j<K
        acc=first[B[j//q]]
        while j<K:
            assert j not in used
            used.add(j)
            v=B[j//q]
            if v in ans and ans[v]!=acc:return None
            ans[v]=acc
            nxt=out[j]
            acc+=F.E[j,nxt];j=nxt
        assert v==T[j-K]
        total+=acc
    assert cost==total
    stats['visited_slots']+=len(used)
    stats['extra_prefix_vertices']+=len(ans)-len(A)-len(T)
    stats['repeated_vertices']+=len(used)-len(ans)+len(A)
    stats['nontrivial_cycle_slots']+=sum(i not in used and out[i]!=i for i in range(K))
    return ans

def attempt(n,E,p,Q):
    A={};k=0
    while k<n:
        j=min(n,max(2*k,1))
        T=[v for v in p[k:j] if v not in A]
        if T:
            A=batch(n,E,A,T,Q)
            if A is None:return None
        k=j
    d=[A[i] for i in range(n)]
    return d if acceptable(n,E,d) else None

def distances(n,E,rng):
    if n==0:return []
    E=list(E)
    for rep in range(100): # diagnostic bound, not a step of the mathematical algorithm
        p=rng.sample(range(n),n)
        d=attempt(n,E,p,4*(2*n-1).bit_length())
        if d is not None:
            assert d==bf(n,E)
            stats['certified_distances']+=1
            return d
        stats['rejected_retries']+=1
    raise AssertionError("too many diagnostic retries")

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    rng=random.Random(737706)
    # A feasible but unattained lower bound must be rejected.
    assert not acceptable(2,[(0,1,0),(1,0,0)],[-1,-1])
    # Two simultaneous targets share a hub and hence need two slots.
    hub=[(0,1,-8),(1,2,-1),(1,3,-1),(2,1,1),(3,1,1)]
    bad=attempt(5,hub,[4,0,2,3,1],1)
    assert bad is None
    for p in itertools.permutations(range(5)):
        assert attempt(5,hub,p,2)==[0,-8,-9,-9,0]
        stats['hub_permutations']+=1
    for _ in range(125):
        n=rng.randrange(2,10)
        a=[rng.randint(-7,9) for _ in range(n)]
        E=[(i,j,a[j]-a[i]+rng.choice((0,0,0,1,4))) for i in range(n)
              for j in range(n) if rng.random()<0.45]
        E.extend(E[:2]);E.extend([(0,0,0)])
        distances(n,E,rng)
        x=attempt(n,E,rng.sample(range(n),n),1)
        if x is None:stats['stress_rejected']+=1
        else:assert x==bf(n,E)
    assert stats['repeated_vertices'] and stats['extra_prefix_vertices']
    print(json.dumps(dict(hub_reject_q1=bad is None,stats=stats),indent=2))
