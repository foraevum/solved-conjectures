# Maximum size of a sum-dominant subset of an interval

For every $n\ge16$, the maximum is **$n-7$**. Both endpoints of the ambient interval may be absent. Differences are taken in the integers, with both signs counted.

* [Lean source](../../lean/SolvedConjectures/Chu2020MSTD.lean)
* [Proof and extremizer formulas](PROOF.md)
* [Independent Python verifier](verify.py)
* [Published Conjecture 1.3](https://math.colgate.edu/~integers/u87/u87.pdf)

The main Lean declaration is `Chu2020MSTD.maximum_mstd_card`. Its `IsGreatest` statement includes attainment and the universal upper bound. The two directions are also available as `exists_mstd_card` and `mstd_card_upper`. For $n\ge19$, `extremizers_classification` gives an if-and-only-if test and proves that the displayed family has cardinality four.

Run the Lean command in the configured Lean project and the Python command in this result directory.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake env lean SolvedConjectures/Chu2020MSTD.lean
```

```sh
python3 -B verify.py
```

The Python verifier counts distinct sums and shifted differences with integer bitmasks, exhausts every subset with at most seven holes for lengths 16 through 27, and checks the finite fringe certificates for longer intervals. The unrestricted bounds use the reductions in the proof.
