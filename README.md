# Exact planar Euclidean bipartite matching via sparse assignments and dual recovery

**MercuryOM · English preprint · Not peer reviewed**

[Read the paper](paper/v0.4-preprint/matching.pdf) · [LaTeX](paper/v0.4-preprint/matching.tex) · [Checksums](paper/v0.4-preprint/SHA256SUMS.txt)

For two lists of n labelled planar points each, this paper proposes a zero-error randomized algorithm minimizing the total ordinary Euclidean length in expected O(n^(9/5+epsilon)) time for each fixed epsilon > 0. The bound is for the stated exact real RAM and relies on the cited explicit real-weight assignment theorem and geometric implementation. No finite-bit complexity bound or optimality of the exponent is claimed.

The paper is the current statement of the proposed result. Internal mathematical review and partial Lean checks do not constitute end-to-end formal verification. AI systems contributed to proof development, programming, drafting and verification. Original contributions © MercuryOM. All rights reserved.

---

## Earlier research notes

# Exact planar Euclidean bipartite matching: revised dependencies

**MercuryOM · v0.3-candidate · Research candidate · Not peer reviewed**

The proposed expected O(n^(9/5 + ε)) time bound is unchanged. The revised argument uses explicit real-weight perfect matching and static additively weighted Voronoi diagrams. It removes the previous fast negative-edge shortest-path and dynamic closest-pair speed assumptions.

Internal review is conditional on Matoya v1, Theorem 1, and its transfer to the stated exact real RAM. There is no end-to-end formal proof of the algorithm. Finite checks cannot establish the asymptotic bound. [Proof, assumptions and test instructions](Review6/README.md).

AI tools assisted research, arguments, code, checks and drafting. Original work © MercuryOM. All rights reserved.

---

## Earlier release notes

# Exact Euclidean bipartite matching in expected O(n^(9/5 + epsilon)) time

**MercuryOM · v0.2-candidate · CANDIDATE — review pending**

For n labelled red points and n labelled blue points in the plane, the proposed algorithm minimizes total ordinary Euclidean length, including ties and coincident points. Its claimed expected time is **O(n^(9/5 + ε))** for every fixed ε > 0. This is an exact real RAM bound, conditional on the cited graph and geometric algorithms working in the specified model. The new recursive argument is under review.

## Proof and checks

[Overview](Round4/README.md) · [Recursive algorithm](Round4/recursion.md) · [External assumptions](Round4/audit.md) · [Limitations](Round4/limits.md) · [Tests](Round4/checks.md). Research notes are in Chinese.

The recursion samples a smaller candidate domain and uses prices to recover an exact matching in the parent problem. The proof must justify price recovery and charge every level. The Python code is a slow reference implementation, not a timing benchmark. RankFour.lean covers auxiliary lemmas only. The earlier review of the 15/8 bound does not certify this improvement.

From Round4 with Python 3.10+ and assertions enabled:

    python -B test4.py
    python -B network.py
    python -B tightness.py

[Previous 15/8 candidate](report.zh.md). The original reference modules remain at the repository root.

AI systems assisted research, drafting, programming and checking. No claim of peer review or priority. Original work © MercuryOM. All rights reserved.
