"""Independent finite checks. Integer arithmetic only, no imports from the draft."""
import json
from itertools import product, permutations, combinations
from collections import Counter


def cuts():
    # All directed tight graphs on s and four ordinary vertices without loops
    # or arcs into s. Vertex subsets use 4-bit masks. Search simple suffixes
    # by set of visited vertices, not by a max-flow implementation.
    n = 4
    bits = [1 << i for i in range(n)]
    U = 15
    sub = [[t for t in range(16) if t & a == t] for a in range(16)]
    orders = [(p[0], p[0] | p[1]) for p in permutations(bits)]
    total = Counter()
    for nbr in product(*[[x for x in range(16) if not x & b] for b in bits]):
        step = [0] * 16
        for i, b in enumerate(bits):
            for a in range(b):
                step[b+a] = step[a] | nbr[i]
        for src in range(1,16):
            def reach(vertices):
                a = src & vertices
                while True:
                    t = (a | step[a]) & vertices
                    if t == a:
                        return a
                    a = t
            if reach(U) != U:
                continue
            total["reachable_graphs"] += 1
            reached = [reach(z) for z in range(16)]
            lost = [U ^ reached[U ^ x] for x in range(16)]
            # Every candidate known set has internal tight paths.
            need = {}
            for a in range(16):
                if reached[a] != a:
                    continue
                total["known_sets"] += 1
                outside = U ^ a
                paths = {b: set() for b in bits if b & outside}

                def visit(available, used):
                    for bit, choices in paths.items():
                        if bit & available:
                            new = used | bit
                            if new not in choices:
                                choices.add(new)
                                visit(step[bit] & (outside ^ new), new)
                visit((src | step[a]) & outside, 0)
                for t in sub[outside]:
                    if not t or t.bit_count() > 2:
                        continue
                    req = [v for v in paths if t & v]
                    assert all(paths[v] for v in req)
                    congest = 1 if len(req) == 1 or any(not (i & j)
                        for i in paths[req[0]] for j in paths[req[1]]) else 2
                    cert = max(((lost[x] & t).bit_count() + x.bit_count()-1)
                               // x.bit_count() for x in sub[outside] if x)
                    assert congest == cert, (nbr,src,a,t,congest,cert)
                    need[a,t] = congest
                    total["cut_vs_explicit_path_sets"] += 1
                    total["two_slots_necessary"] += (congest == 2)
            # The only possibly overfull batch for Q=1 is k=2.
            # Prefix size two implies an enlarged A can only reduce
            # the two-target case to singleton/empty, already checked.
            for first, early in orders:
                late = U ^ early
                good = not any(not (early & lost[x]) and (late & lost[x]) == late
                               for x in bits)
                total["graph_orders"] += 1
                total["q1_bad_orders"] += not good
                if good and reached[early] == early:
                    assert need[early,late] == 1
                assert first & early
    return dict(total)


def slots():
    # Contract the permutation network to free supply-to-slot arcs.
    # Enumerate EVERY optimum, not a tie-selected answer. A and the cost
    # of its incoming witnesses are represented by three first-step values.
    n = 3
    q = 2
    N = n*q
    E = [(i,j) for i in range(n) for j in range(n) if i != j]
    T = (0,1)
    feasible = []
    count = Counter()
    for perm in permutations(range(N + len(T))):
        if any(not ((j < N and (j == i or j//q != i//q))
                    or (j >= N and T[j-N] == i//q))
               for i,j in enumerate(perm[:N])):
            continue
        if any(j >= N for j in perm[N:]):
            continue
        seen = set()
        routes = []
        for z in perm[N:]:
            path = []
            while z < N:
                assert z not in seen
                seen.add(z)
                path.append(z//q)
                z = perm[z]
            assert path[-1] == T[z-N]
            routes.append(tuple(path))
        extra = [(i//q,perm[i]//q) for i in range(N) if i not in seen and perm[i]!=i]
        edges = extra + [e for r in routes for e in zip(r,r[1:])]
        feasible.append((routes,extra,[E.index(e) for e in edges]))
    count["feasible_contracted_permutations"] = len(feasible)
    for costs in product((-1,0,1),repeat=len(E)):
        c = dict(zip(E,costs))
        if any(sum(c[p[i],p[(i+1)%l]] for i in range(l)) < 0
               for l in (2,3) for p in permutations(range(n),l)):
            continue
        count["digraphs"] += 1
        cache = [(r,f,sum(costs[e] for e in J)) for r,f,J in feasible]
        for a in product((-1,0),repeat=n):
            d = list(a)
            for _ in range(n-1):
                d = [min([d[j]] + [d[i]+c[i,j] for i in range(n) if i!=j])
                     for j in range(n)]
            count["instances"] += 1
            opt = 0
            for routes,extra,base in cache:
                score = base + sum(a[r[0]] for r in routes)
                assert score >= d[0]+d[1]
                if score > d[0]+d[1]:
                    continue
                opt += 1
                assert sum(c[e] for e in extra) == 0
                count["optimal_with_isolated_cycle"] += bool(extra)
                visits = []
                for r in routes:
                    s = a[r[0]]
                    for i,v in enumerate(r):
                        if i:
                            s += c[r[i-1],v]
                        assert s == d[v]
                        visits.append(v)
                    count["routes_revisiting_vertex"] += (len(set(r)) < len(r))
                count["optimal_with_shared_vertex"] += len(set(visits)) < len(visits)
            assert opt
            count["optima"] += opt
    # A deliberate violation of the capacity theorem's hypothesis:
    # two terminals behind one bottleneck, direct starts cost zero.
    # Single slots cannot attain -2. This graph does not have a negative cycle.
    a = (0,0,0)
    c = {(2,0):-1,(2,1):-1}
    def try_one():
        for p in permutations(range(5)):
            if any(j>=3 for j in p[3:]):
                continue
            if all(i==j or (i,j) in c or (j>=3 and i==T[j-3])
                   for i,j in enumerate(p[:3])):
                yield sum(c.get((i,j),0) for i,j in enumerate(p[:3]))
    assert min(try_one()) == -1
    count["negative_control_single_slot_cost"] = -1
    count["negative_control_required_cost"] = -2
    return dict(count)


def switches():
    # Enumerate all disjoint paths, including all partial requests through a
    # width-4 network. A path from i to j has one of two middle switches.
    checks = Counter()
    for l in range(5):
        for starts in combinations(range(4),l):
            for outs in permutations(range(4),l):
                routes = 0
                for colors in product((0,1),repeat=l):
                    if (len(set(zip((i//2 for i in starts),colors))) == l and
                            len(set(zip(colors,(j//2 for j in outs)))) == l):
                        routes += 1
                assert routes
                checks["partial_injections"] += 1
                checks["routings"] += routes
    return dict(checks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps(dict(cuts=cuts(),slots=slots(),switches=switches()),indent=2))
