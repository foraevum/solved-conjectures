# Qu and Zang's Conjecture 1.7 on hook lengths

![DISPROVED · LEAN 4 VERIFIED](https://img.shields.io/badge/DISPROVED-%C2%B7%20LEAN%204%20VERIFIED-256c48)

Across all partitions of 13 into odd parts, five cells have hook length 10 and six have hook length 11. This reverses the proposed inequality at the smallest possible partition size. Every even hook length $k\ge 10$ gives a reversal at $n=k+3$, with counts $5$ and $k/2+1$.

Qu and Zang proposed that $b_{2,k}(n)\ge b_{2,k+1}(n)$ for all even integers $k\ge 8$ and integers $n\ge 0$ with $n\ne k+1$. Here $b_{2,h}(n)$, also denoted $o_h(n)$ and written `o h n` in Lean, counts hooks of length $h$ across all partitions of $n$ into odd parts. The excluded size for $k=10$ is 11. [Conjecture 1.7 in the authors' preprint](https://arxiv.org/html/2501.13753v1#S1)

## Reproduce the result

The [elementary proof](PROOF.md) classifies marked cells by the number of boxes outside their hook. The [Python verifier](verify.py) independently enumerates odd partitions and counts their hooks. From the repository root, run

```sh
python3 -I results/qu-zang-2026-conj-1-7/verify.py
```

The output lists every eligible pair with $8\le k\le n\le 13$ and checks the diagonal formula for even $k$ from 8 through 30.

The [Lean formalization](../../lean/SolvedConjectures/QuZang2026.lean) exposes `smallest_counterexample`, `minimality`, `diagonal_counts`, `infinite_counterexamples` and `conjecture_1_7_false` in namespace `QuZang2026`. From the repository root, run

```sh
export PATH="$HOME/.elan/bin:$PATH"
cd lean
lake env lean SolvedConjectures/QuZang2026.lean
```

The module targets Lean 4.37.0-rc1 with the pinned Mathlib dependencies. It prints an axiom audit for all 20 public theorems. Each of the five results named above reports `[propext, Classical.choice, Quot.sound]`.

Qu and Zang, “On the hook length biases of the 2- and 3-regular partitions,” *Journal of Number Theory* **280** (2026), 455–480, Conjecture 1.7. [DOI 10.1016/j.jnt.2025.08.016](https://doi.org/10.1016/j.jnt.2025.08.016)
