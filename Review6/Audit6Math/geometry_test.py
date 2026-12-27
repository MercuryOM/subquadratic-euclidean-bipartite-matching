"""Exact checks for the event geometry and the deletion argument. No draft imports."""
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import json


def two_events():
    # Sites are (x,y,w). Rotation of (-1,0), (1,0), (0,1/4) by
    # cos=4/5, sin=3/5. One triple occurs twice in the true weighted diagram.
    S = [(F(-4,5),F(-3,5),F(0)),(F(4,5),F(3,5),F(0)),(F(-3,20),F(1,5),F(3,4))]
    out = []
    for x,y,t in [(F(0),F(0),F(1)),(F(-9,20),F(3,5),F(37,20))]:
        slopes = []
        for u,v,w in S:
            a = t-v-w
            assert a>0 and t-y-w>0
            assert (x-u)**2+(y-v)**2 == (t-y-w)**2
            assert y==v+a/2-(x-u)**2/(2*a)
            slopes.append((u-x)/a)
        order = sorted(range(3),key=lambda i:slopes[i])
        l,m,r = [slopes[i] for i in order]
        assert l<m<r
        # Along the outer intersection x'(t) = -(l+r)/2.
        drift = (m-l)*(m-r)/2
        assert drift<0
        out.append(dict(x=str(x),y=str(y),time=str(t),slopes=list(map(str,slopes)),
                        removed=order[1],drift=str(drift)))
    assert out[0]['removed']!=out[1]['removed']
    return out


def dist2(p,q):
    return (p[0]-q[0])**2+(p[1]-q[1])**2


def cmp(a,u,b,v):
    # sign of sqrt(a)+u - sqrt(b)-v for nonnegative rational a,b
    if v<u:
        return -cmp(b,v,a,u)
    if u==v:
        return (a>b)-(a<b)
    d = v-u
    t = a-b-d*d
    if t<0:
        return -1
    z = t*t-4*b*d*d
    return (z>0)-(z<0)


def ties():
    # In this finite test only, use tiny rational label/coordinate shifts.
    # This is not a numerical implementation of formal perturbation.
    pts = list(product(range(-1,2),repeat=2))
    sites = list(product(pts,range(-2,3)))
    c = Counter()
    for q in pts:
        for (a,u),(b,v) in product(sites,repeat=2):
            z = cmp(dist2(a,q),u,dist2(b,q),v)
            w = cmp(dist2((a[0]+F(1,10**7),a[1]-F(1,10**8)),q),u+F(1,10**5),
                    dist2((b[0]-F(1,10**6),b[1]+F(1,10**9)),q),v+F(1,1000))
            assert w==(z or -1)
            c["pairs"] += 1
            c["equal_true_values"] += z==0
            c["coincident_equal"] += a==b and u==v
            c["dominance_boundary_ties"] += a!=b and (v-u)**2==dist2(a,b) and z==0
    return dict(c)


def traversal():
    # Genuine unweighted planar diagrams, including cocircular samples.
    # Each closed convex cell is a whole piece, so no vertical cuts required.
    def clip(P,u,v):
        def h(z):
            return dist2(z,u)-dist2(z,v)
        ans=[]
        for x,y in zip(P,P[1:]+P[:1]):
            a,b=h(x),h(y)
            if a<=0:
                ans.append(x)
            if a*b<0:
                ans.append(tuple(i + (j-i)*F(a,a-b) for i,j in zip(x,y)))
        return ans
    pts=list(product(range(-1,2),repeat=2))
    checks=Counter()
    box=[(-3,-3),(3,-3),(3,3),(-3,3)]
    for n in range(1,7):
        for S in combinations(pts,n):
            checks["diagrams"] += 1
            cells={}
            for u in S:
                P=box
                for v in S:
                    if v!=u:
                        P=clip(P,u,v)
                cells[u]=P
            nb={u:set() for u in S}
            for u,v in combinations(S,2):
                endpoints={x for x in cells[u] if dist2(x,u)==dist2(x,v)}
                if len(endpoints)>=2:
                    nb[u].add(v)
                    nb[v].add(u)
                elif len(endpoints)==1:
                    checks["point_contacts_ignored"] += 1
            for p in set(pts)-set(S):
                minima={u for u in S if dist2(u,p)==min(dist2(v,p) for v in S)}
                # Linear squared-distance difference has its minimum at a vertex.
                diff={u:min(dist2(x,p)-dist2(x,u) for x in cells[u]) for u in S}
                truth={u for u in S if diff[u]<0}
                checks["touch_only"] += sum(h==0 for h in diff.values())
                for src in minima:
                    seen={src}
                    q=[src]
                    for u in q:
                        for v in nb[u]-seen:
                            if diff[v]<0:
                                q.append(v)
                                seen.add(v)
                    assert seen==truth, (S,p,src)
                    checks["walks"] += 1
                    checks["starts_with_ties"] += len(minima)>1
    return dict(checks)


def scales():
    # Track, at one fixed query, sorted sets H_j before pruning. Arbitrary
    # nested pruning containing h, and any maximum sample roof consistent
    # with coverage and sample size. All records better than h are dead.
    # Ignore all optional additional list entries and higher deletions,
    # which can only cause more purges.
    cnt=Counter()
    for b in range(1,10):
        for h in range(b):
            low=(1<<h)-1
            @lru_cache(None)
            def rec(j,H):
                k=1<<j
                m=H.bit_count()
                roofs=[m+1] if m<2*k else range(k,m-m//(2*k)+2)
                keep=die=miss=0
                for roof in roofs:
                    covered=(low&H).bit_count()<roof
                    # At k=1, h must survive. Retaining only h is the
                    # weakest possible history for counting marks.
                    if j==0:
                        if covered:
                            keep += 1
                        else:
                            miss += 1
                        continue
                    optional=H^(1<<h)
                    sel=optional
                    while True:
                        finer=sel|(1<<h)
                        a,d,z=rec(j-1,finer)
                        if covered and (low&finer).bit_count()>=k//2:
                            die += a+d+z
                        else:
                            keep += a
                            die += d
                            miss += z
                        if sel==0:
                            break
                        sel=(sel-1)&optional
                return keep,die,miss
            a,d,z=rec((b-1).bit_length(),(1<<b)-1)
            assert z==0
            cnt["covered_if_still_active"]+=a
            cnt["earlier_purge_required"]+=d
            cnt["miss"]+=z
            rec.cache_clear()
    # Nearest-only refresh fails when the closest site disappears from
    # a different block. Blue sites y,d,p inserted in this order, then red q.
    blocks=[(1,4),(0,)]
    q=0
    candidates={min(sum(blocks,()),key=lambda b:abs(q-b))}
    assert candidates=={0}
    blocks.pop()
    live=set(sum(blocks,()))
    assert not (candidates&live) and min(live)==1
    return dict(cnt)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps(dict(events=two_events(),ties=ties(),stars=traversal(),
                          histories=scales()),indent=2))
