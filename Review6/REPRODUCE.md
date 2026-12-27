# Reproducing the checks

Start in the extracted review directory containing this file. Preserve the directory layout. The Python checks run offline with CPython 3.13 and its standard library. Use normal assertion settings and leave PYTHONOPTIMIZE unset.

~~~sh
python -B check_all.py
~~~

The driver runs the six scripts in separate processes. It compares each decoded JSON object with the adjacent reference file. A successful run prints six PASS lines. To inspect any result directly, run, for example, `python -B Round6/integration.py`.

| Check | Expected observations | Boundary |
| --- | --- | --- |
| Round6/slots.py | 125 certified distance runs and a rejected one-slot hub example | Small explicit networks |
| Round6/integration.py | 81 + 36 + 6 instances, 1,185 certified price computations, 123 rejected altered certificates | Exhaustive permutation comparisons, scan-based geometry and slow matching |
| Round6/dynamic.py | 400,512 nearest-neighbor checks and 1,744 pair checks | Finite tables with coverage supplied |
| Audit6Math/flows.py | 46,592 reachable graphs and 171,904 optima in contracted examples | Tests the cut and routing arguments |
| Audit6Math/return_test.py | 4,096 quota tables and 126,976 recovery inputs | Checks ties and maximum-cardinality recovery |
| Audit6Math/geometry_test.py | Two weighted events, 465 diagrams and zero misses in the abstract history count | Uses memoized counts, without a full continuous sweep implementation |

The four earlier helper files are Round1/check.py, Round3/reference.py, Round4/network.py and Round4/reference4.py. Machine speed on these examples gives no evidence about asymptotic performance. See [test design](Round6/checks.md).

## Local Lean checks

Use Lean 4.24.0 and a prepared Mathlib environment pinned to [f897ebcf](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). One way to obtain this environment is the upstream checkout below. Use Bash with Git and elan. Set the review directory before changing directories and use a new, separate checkout.

~~~sh
review="$PWD"
git clone https://github.com/tomabou/weighted_bipartite_matching_near_linear.git ../matching-upstream
cd ../matching-upstream
git checkout --detach 1c6e41980bf1ffa188b5c19cb06f74e883855f9b
sha256sum --check --quiet PROOF-SHA256SUMS
bash scripts/cache.sh
lake exe cache get $(awk '$1 == "import" {print $2}' "$review/Round6/RoundSix.lean" "$review/Audit6Time/Supplement.lean" | sort -u)
lake env lean -DwarningAsError=true "$review/Round6/RoundSix.lean"
lake env lean -DwarningAsError=true "$review/Audit6Time/Supplement.lean"
~~~

Compare the five declarations in [lean.log](Round6/lean.log) and six in [local.log](Audit6Time/local.log). The logs list propext, Classical.choice and Quot.sound. The local results concern counting, certificates, particular algebraic identities and exponent calculations. They leave the full data structures, program semantics, randomness and time proof outside Lean.

## Separate upstream theorem

For the upstream authors’ verification procedure, continue inside that checkout with network access for missing dependencies.

~~~sh
bash verify-binary.sh
lake env lean -DwarningAsError=true "$review/Audit6Time/Inspect.lean"
~~~

See the [pinned verification guide](https://github.com/tomabou/weighted_bipartite_matching_near_linear/tree/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/verification/near). The expected SHA-256 of PROOF-SHA256SUMS is `b589983d26454af1565366421910d7dad295b4f7742255157ced688878223372`. The [record](Audit6Time/sources.json) identifies 739 proof inputs. The [cached replay](Audit6Time/replay.log) rechecked 19,596 project declarations. The [inspection output](Audit6Time/types.log) gives details of the upstream program. Those logs refer to an earlier replay of compiled objects. The packaging check used a prepared Lean environment for the two local files. A fresh upstream build was not run as part of packaging.

For archive integrity, use `sha256sum --check SHA256SUMS` from the extracted review directory. The manifest covers every other file in that directory. On Windows use a binary-preserving extraction or checkout to avoid line-ending changes.
