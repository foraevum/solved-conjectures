# Running versus hiding and Metropolis relaxation

On an 11-vertex graph, a blind mouse can beat every static hide by moving once. In a different problem, complete graphs and the 12-cycle give opposite comparisons for the relaxation time of a Metropolis chain.

| Model | Result | Lean theorem |
|---|---|---|
| Cat starts at vertex 1 | The static optimum over all ordered start-target pairs is $378/11$. Moving from 10 to 9 at clock time 17 gives a mean in $[35.397753449094,35.397753449095]$. | `CatMouse.static_optimum`, `CatMouse.moving_beats_every_hide` |
| Cat starts from its stationary law | The best static target is 9, with mean $10585/374$. The same move gives a mean in $[26.398161085201,26.398161085202]$. | `CatMouse.stationary_hiding_optimum`, `CatMouse.stationary_move_below_optimum` |
| Complete graph, every $n\ge3$ | $\tau(1/2)/\tau(0)=1+(n-1)^2/(2n-1)$. These ratios have no universal upper bound. | `CompleteWalk.complete_graph_exact`, `CompleteWalk.ratio_unbounded` |
| 12-cycle, generators $\pm1$ | $\tau(1/2)<200/29<\tau(0)=1/(1-\sqrt3/2)$. | `Cycle12.relaxation_bracket` |

Lean proves the strict comparisons and exact static and spectral formulas. The standalone Python verifier certifies the displayed decimal intervals using rational bounds. [Lean module](../../lean/SolvedConjectures/AldousOpenProblems.lean) · [Proof and verbatim axiom audit](PROOF.md) · [Python verifier](verify.py)

## Problem statements

Open Problem 4.20 maximizes over the cat's starting vertex as well as the mouse's strategy. This gives the first row of the table. Averaging the cat's start against its stationary law gives the second row. [Original game and Open Problem 4.20](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch4.S3.html)

The 2009 question (i) asks whether the relaxation time decreases with the stopping parameter. It increases strictly on every complete graph. Question (ii) writes the benchmark as $\tau(\infty)$ while defining the uniform target at $p=0$. Reading that symbol as the infinite-mean stopping-time limit gives the benchmark $\tau(0)$, for which the complete-graph ratios are unbounded. The 12-cycle supplies the reverse comparison. [Original Metropolis questions](https://www.stat.berkeley.edu/~aldous/Research/OP/cayley.html)

## Reproduce

From the repository root, using the pinned Lean `v4.37.0-rc1` and its cached Mathlib dependencies, run

```sh
export PATH="$HOME/.elan/bin:$PATH" && cd lean && lake env lean SolvedConjectures/AldousOpenProblems.lean
```

From this results directory, the independent verifier requires only Python 3 and its standard library.

```sh
python3 verify.py
```

The pinned Lean compiler exited 0 in 5.577 seconds with zero errors and zero warnings. All 65 public theorems were audited. The standalone Python verifier also exited 0.
