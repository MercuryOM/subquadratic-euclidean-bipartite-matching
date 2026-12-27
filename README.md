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
