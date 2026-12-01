# Sharp thresholds for partition Jensen polynomials, degrees 6 to 12

The least shifts after which every partition Jensen polynomial is hyperbolic are **610, 908, 1269, 1701, 2210, 2787, and 3455**, in degree order. The 2019 preprint lists these values as conjectural minima after finite testing. Its Theorem 4 proves eventual hyperbolicity for each fixed degree. [Preprint, p. 3](https://arxiv.org/pdf/1902.07321v2#page=3)

| Degree | Last failure | Distinct real roots there | Least threshold | Uniform analytic tail begins |
|---:|---:|---:|---:|---:|
| 6 | 609 | 4 | 610 | 1600 |
| 7 | 907 | 5 | 908 | 4000 |
| 8 | 1268 | 6 | 1269 | 6000 |
| 9 | 1700 | 7 | 1701 | 15000 |
| 10 | 2209 | 8 | 2210 | 9000 |
| 11 | 2786 | 9 | 2787 | 14000 |
| 12 | 3454 | 10 | 3455 | 24000 |

**Lean coverage.** The polynomial is $\sum_{j=0}^d\binom dj p(n+j)X^j$ in $\mathbb R[X]$, with $p(n)$ defined as the cardinality of the type of partitions of $n$. Lean proves that all seven predecessor polynomials fail to split over the reals. It proves splitting at every shift from each listed threshold through **23,999**, covering **155,060 degree-shift pairs**. A further equivalence reduces all seven infinite assertions to hyperbolicity in degree 12 for every shift from 24,000 onward. [Lean module](../../lean/SolvedConjectures/GriffinOnoJensen.lean)

**Infinite tails.** The written proof derives uniform inequalities from the two-term partition expansion and its published remainder estimate. The standalone Python verifier checks their rational bounds, replays exact Sturm counts on all 73,593 positive shifts below the seven analytic cutoffs, and checks squarefreeness at every failure. The full infinite conclusion uses the written analysis and this computation. The Lean proof covers parts of the analysis, including the grouped error's strict decrease and the degree-six Hermite sign bounds. [Proof and axiom output](PROOF.md) · [Standalone verifier](verify.py)

## Replay

Run the Python replay from this result's directory.

```sh
python3 -B verify.py
```

The verifier uses the Python standard library. Both certificate orders require exactly $d+1$ strictly increasing rational abscissas. Regression tests include a permutation that preserves all signs and the alternating two-point list that previously passed.

Run the Lean check from the repository's Lean project with its pinned Mathlib cache available.

```sh
export PATH="$HOME/.elan/bin:$PATH" && lake env lean SolvedConjectures/GriffinOnoJensen.lean
```

The verified run exited 0 in 70.54 seconds for Lean and 146.42 seconds for Python. All 50 axiom reports contained only standard axioms. Two lines from the Lean run follow. [Full verbatim output](PROOF.md#kernel-output)

```text
'GriffinOnoJensen.lastFailures' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.seven_thresholds_iff_degree12_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
```
