# Four domination numbers on a reflected grid

On the reflected four-by-four grid, weak 2-domination, ordinary 2-domination, 2-rainbow domination and singleton 2-rainbow domination all have minimum weight **7**. The proposed strict lower bound is **8**. On a grid of width four and circumference $4k$, every odd $k$ gives a coloring of weight $7k<8k$.

The primary source specifies the four parameters in §3.1 and the reflected-bundle conjecture in §5. [Journal article](https://doi.org/10.1007/s40314-025-03201-2)

The numerical distinction matters. On this same graph the classical Roman minimum is **8** and the weak Roman minimum is **6**. The Python verifier checks both by complete enumeration.

[Proof and witness](PROOF.md) · [Lean source](../../lean/SolvedConjectures/ZerovnikMobius.lean) · [Independent Python verifier](verify.py)

Run `python3 -IB verify.py` from this directory. In the Lean project, run `lake env lean SolvedConjectures/ZerovnikMobius.lean`. The module prints its theorem dependencies.
