# Exact planar Euclidean bipartite matching in expected $O_\varepsilon(n^{9/5+\varepsilon})$ time

**Research candidate · Round 6 · internal review only**

Given two labelled lists of $n$ points each in the plane, return a permutation $\pi$ minimizing

$$
\sum_{i=0}^{n-1}\lVert r_i-b_{\pi(i)}\rVert_2.
$$

The lists may contain coincident points, arbitrary real coordinates and ties. Any minimizer is acceptable. The input consists of coordinates. The algorithm pays for every distance it uses.

## Two guarantees in the proposed proof

| Program | Time | Output on each fixed input |
| --- | --- | --- |
| Restart after a failed check or timeout | Expected $O_\varepsilon(n^{9/5+\varepsilon})$ for each fixed $\varepsilon>0$ | Halts almost surely. Every answer returned is exactly optimal. |
| One time-limited attempt | $O(n^{29/16})$ on every random tape | Always returns a permutation. At least $2/3$ of the tapes give an optimum. The fallback is the identity permutation. |

The exponent saving in the second row is $3/16$. This row addresses the quantifiers of [TCS-7377](https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/RealPrograms.lean#L88-L94). The model is a uniform exact real RAM with rational constants, arithmetic, comparisons, nonnegative square roots, ordinary integer addressing and fair bits. There is no spread or precision parameter. Neither row establishes deterministic worst-case exact time, a bit-complexity bound or the optimal complexity asked about in [TOPP 6](https://topp.openproblem.net/p6).

## What changed since v0.2

The [previous candidate](https://github.com/MercuryOM/subquadratic-euclidean-bipartite-matching/blob/164bd8096e14cb34ee2e4daf73a2e65a20642b58/Round4/README.md) already stated both exponents. This revision changes how the proof obtains prices, maintains geometric searches and verifies the answer.

1. The algorithm uses explicit minimum-cost perfect matching to recover feasible prices. It routes batches of tight paths through a bounded number of copies of each vertex. Group quotas use reweighted Dijkstra searches. The argument no longer invokes a fast negative-weight shortest-path theorem.
2. The geometric search builds multiple static additively weighted Voronoi diagrams. The proof accounts for deletions and renewed candidates. It uses ideas from [Kaplan et al.](https://arxiv.org/pdf/1604.03654v4#page=26) without invoking their dynamic closest-pair time bound.
3. A separate full static check verifies the permutation and all cost inequalities before acceptance. It checks equality on the matched edges. This certificate prevents an erroneous internal query from turning into an accepted suboptimal solution.

## Related work on assignments

[Gattani, Raghvendra and Shirzadian](https://proceedings.nips.cc/paper_files/paper/2023/hash/a24a75ef009ee73b160653c16b18f00e-Abstract-Conference.html) give an exact algorithm with an improved expected bound for independent samples and a spread factor. The present claim concerns every fixed pair of input lists.

Two December preprints are particularly relevant. [Scalable Exact Optimal Transport Assignments](https://arxiv.org/pdf/2612.22399#page=11) also combines random assignments, dual prices and candidate enrichment. It analyzes convergence and reports numerical performance for prescribed accuracy. [deblais](https://arxiv.org/abs/2612.10976) develops a linear-memory network simplex for discrete transport. We distinguish these guarantees from a uniform bound on the total work for an exact permutation.

## Assumptions and evidence

The bound relies on [Matoya, Theorem 1, Hexagon 2612.06996v1](https://hexagonmath.org/pdf/2612.06996v1#page=1), a recent preprint on explicit real-weighted bipartite graphs. Only its minimum-cost perfect matching output is needed. The [pinned Lean theorem](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/BinaryNear/Main.lean#L312) is upstream work. The complete geometric graph has $n^2$ edges. The [recursive reduction](Round6/algorithm.md) is essential to controlling the total size of the explicit calls.

The proof also uses [Fortune, Theorem 4.4](https://www.ibr.cs.tu-bs.de/courses/ws2526/ag/material/papers/Ch4/Fortune-1987-voronoi.pdf#page=20) for static weighted point sites, fixed-complexity real algebraic predicates and standard graph and data structure results. The model simulations and the combined time analysis are mathematical arguments.

Read the technical notes in Chinese together with both sets of internal review notes.

| Topic | Proof | Review details |
| --- | --- | --- |
| Recursion, ties and recovery | [Algorithm](Round6/algorithm.md) | [Recovery](Audit6Math/recovery.md) · [Cost](Audit6Time/cost.md) |
| Prices from perfect matchings | [Paths](Round6/paths.md) | [Cuts and routes](Audit6Math/paths.md) |
| Weighted geometry | [Search](Round6/geometry.md) | [Events](Audit6Math/static.md) · [Static construction](Audit6Time/static.md) · [Deletion](Audit6Math/dynamic.md) · [Cost of updates](Audit6Time/dynamic.md) |
| Verification, budgets and randomness | [Model](Round6/model.md) | [Instructions and probability](Audit6Time/machine.md) |

[Finite checks and Lean replay instructions](REPRODUCE.md) · [Mathematical review](Audit6Math/README.md) · [Time and model review](Audit6Time/README.md)

AI systems assisted the research, writing, code and checks. The reviews are internal. The six finite tests and eleven local Lean lemmas cover parts of the argument. A full implementation of the fast algorithm and an end-to-end Lean proof of the benchmark proposition remain outstanding. No claim of external peer review or priority is made.
