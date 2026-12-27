"""Independent exact finite checks for quotas, tight phases and rank recovery."""
from itertools import product, permutations, combinations_with_replacement
from collections import Counter
import json


def quotas():
    I = range(3)
    cap = (2,1,1)
    stats = Counter()
    for table in product((-1,1), repeat=12):
        cost = lambda z,j: table[3*z+j]
        owner, pi = [], [0]*3
        for z in range(4):
            s = max(pi[i]-cost(z,i) for i in I)
            d = [cost(z,i) + s - pi[i] for i in I]
            prev = [(-1,z)]*3
            unsettled = set(I)
            while unsettled:
                a = min(unsettled,key=lambda i:(d[i],-i))
                unsettled.remove(a)
                for j in unsettled:
                    for u in range(z):
                        if owner[u] != a:
                            continue
                        w = cost(u,j)-cost(u,a) + pi[a]-pi[j]
                        assert w >= 0
                        if d[a]+w < d[j]:
                            d[j],prev[j] = d[a]+w,(a,u)
            pi = [d[j]+pi[j]-s for j in I]
            dest = min((j for j in I if owner.count(j)<cap[j]), key=lambda j:(pi[j],j))
            owner.append(None)
            seen = set()
            while dest != -1:
                assert dest not in seen
                seen.add(dest)
                a,u = prev[dest]
                assert u==z or owner[u]==a
                owner[u],dest = dest,a
            stats["longest_path"] = max(stats["longest_path"], len(seen))
            stats["moves"] += len(seen)-1
            assert all(owner.count(j)<=cap[j] for j in I)
            for u,j in enumerate(owner):
                costs = [cost(u,i)-pi[i] for i in I]
                assert costs[j]==min(costs)
                stats["tied_minima"] += costs.count(costs[j]) > 1
        assert tuple(owner.count(i) for i in I)==cap
        assert sum(cost(u,i) for u,i in enumerate(owner)) == min(
            sum(cost(u,i) for u,i in enumerate(p)) for p in permutations([0,0,1,2]))
        stats["tables"] += 1
    return dict(stats)


def phases_and_paid():
    I = range(4)
    perms = list(permutations(I))
    masks = [sum(1<<(4*i+j) for i,j in enumerate(p)) for p in perms]
    stats = Counter()
    # Every labeled graph, each feasible diagonal-prefix seed. Canonical seed
    # shapes represent all initial matchings after relabeling both sides.
    for g in range(1<<16):
        A = [[j for j in I if g >> (4*i+j) & 1] for i in I]
        C = [[0 if j in A[i] else 1 + (7*i+11*j+i*j)%5 for j in I] for i in I]
        rank = max((g&m).bit_count() for m in masks)
        opt = min(sum(C[i][j] for i,j in enumerate(p)) for p in perms)
        for k in range(5):
            if k and k-1 not in A[k-1]:
                break
            stats["seeds"] += 1
            M = {i:i for i in range(k)}
            last = 0
            while True:
                inv = {v:u for u,v in M.items()}
                roots = [i for i in I if i not in M]
                depth = {i:0 for i in roots}
                front = list(roots)
                left = set(I)
                levels = []
                while front:
                    layer = set()
                    for i in front:
                        adjacent = left.intersection(A[i])
                        left -= adjacent
                        layer |= adjacent
                    free = layer.difference(inv)
                    if free:
                        levels.append(free)
                        break
                    levels.append(layer)
                    front = [inv[j] for j in sorted(layer)]
                    depth.update((i,len(levels)) for i in front)
                else:
                    break
                assert len(levels) > last
                last = len(levels)
                stats["phases"] += 1
                stats["longest_path_edges"] = max(stats["longest_path_edges"],2*last-1)
                change = {}

                def dfs(i):
                    B = levels[depth[i]]
                    for j in A[i]:
                        if j not in B:
                            continue
                        B.remove(j)
                        if j not in inv or dfs(inv[j]):
                            change[i]=j
                            return True
                        stats["failed_blue_discarded"] += 1
                    return False
                added = sum(dfs(i) for i in roots)
                assert added and len(change)==added*last
                M.update(change)
                assert len(set(M.values()))==len(M)==len(inv)+added
            assert len(M)==rank and all(j in A[i] for i,j in M.items())
            x,y = [0]*4,[0]*4
            for root in [i for i in I if i not in M]:
                inv = {v:u for u,v in M.items()}
                B = {}
                R = {root:-x[root]}
                outside = set(I)
                Z = 0
                while True:
                    raw,i,j = min((C[i][j]+R[i]+y[j],i,j) for i in R for j in outside)
                    assert raw>=Z
                    stats["zero_steps"] += raw==Z
                    Z = raw
                    outside.remove(j)
                    B[j] = (i,Z)
                    if j not in inv:
                        break
                    h = inv[j]
                    assert h not in R
                    R[h] = Z-x[h]
                for r,key in R.items():
                    x[r] = Z-key
                for b,(_,start) in B.items():
                    y[b] += Z-start
                while True:
                    i = B[j][0]
                    prev = M.get(i)
                    M[i] = j
                    if prev is None:
                        break
                    j = prev
                assert len(set(M.values()))==len(M)==len(inv)+1
                assert all(x[i]-y[j] <= C[i][j] for i in I for j in I)
                assert all(x[i]-y[j] == C[i][j] for i,j in M.items())
                stats["paid_paths"] += 1
            assert sum(x)-sum(y)==opt==sum(C[i][M[i]] for i in I)
    # r=(0,2), b=(-1,1), dual red 1, blue 0.
    D = [[1,1],[3,1]]
    assert D[0][0]+D[1][1] < D[0][1]+D[1][0]
    # Deleting only (1,0) from the swapped child leaves a maximal
    # matching, yet the length-three path restores both at no cost.
    assert D[1][0]>1 and D[0][1]==D[0][0]==D[1][1]==1
    stats["maximal_only_counterexample"] = D
    return dict(stats)


def rank_check():
    # Normalized x=0, C in {0,1}, T=3. Keep a maximum prefix matching of
    # size k. Witness condition is >=, without assuming tightness in C.
    # Deliberately a relaxation of sample feasibility and realizability.
    I = range(3)
    perms = list(permutations(I))
    masks = [sum(1<<(3*i+j) for i,j in enumerate(p)) for p in perms]
    stats = Counter()
    for g in range(512):
        k = max((g&m).bit_count() for m in masks)
        if k==3 or any(not (g>>(4*i)&1) for i in range(k)):
            continue
        C = [1-(g>>e&1) for e in range(9)]
        # Alternating reachability. A zero mark means reachable.
        R = set(range(k,3))
        while True:
            B = {j for i in R for j in I if C[3*i+j]==0}
            assert all(j<k for j in B)
            if B <= R:
                break
            R |= B
        assert all((i in R)==(i in B) for i in range(k))
        rounds = []
        for f in product((0,1),repeat=3):
            for h in product((0,-1), repeat=k):
                h += (0,)*(3-k)
                gap = [f[i]-h[j]-C[3*i+j] for i in I for j in I]
                W = [p for p in perms if all(gap[3*i+p[i]]>=0 for i in I)]
                if not W:
                    continue
                v = sum(1<<e for e,z in enumerate(gap) if z>0)
                ri = [int(f[i]>0 or (f[i]==0 and i not in R)) for i in I]
                bi = [int(h[j]>0 or (h[j]==0 and j not in B)) for j in I]
                assert all(ri[i]>=bi[p[i]] for i in I for p in W)
                assert all(ri[i]<=bi[i] or gap[4*i]>0 for i in range(k))
                strict = all(any(gap[3*i+p[i]]>0 for i in I) for p in W)
                rounds.append((f,h,v,strict))
                stats["witness_checks"] += len(W)
        for a,b,c in combinations_with_replacement(rounds,3):
            F = a,b,c
            w = min(sum(t[0][i]==0 for t in F) for i in range(k,3))-1
            if w < 1:
                continue
            lowest = [min(t[1][j] for t in F) for j in I]
            if not any(all(F[p[j]][1][j]==lowest[j] for j in I) for p in perms):
                continue
            v,z,u = a[2],b[2],c[2]
            H = 3 if v&z&u else 2 if (v&z or v&u or z&u) else int(bool(v|z|u))
            assert (3-k)*(w+1) <= k*H
            stats["valid_multisets_max_w"] += 1
            stats["equality"] += (3-k)*(w+1)==k*H
            stats["strict_witness_forced"] += any(t[3] for t in F)
    assert stats["equality"] and stats["strict_witness_forced"]
    return dict(stats)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps(dict(quotas=quotas(),rank=rank_check(),recovery=phases_and_paid()),indent=2))
