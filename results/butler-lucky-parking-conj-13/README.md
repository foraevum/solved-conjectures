# Lucky parking spots

Butler, Hadaway, Lenius, Martens and Moats ask for the number of labeled parking functions whose occupant of a fixed spot preferred that spot. Their Conjecture 13 predicts a rational polynomial correction and a fixed-spot probability limit. [Journal article, p. 10](https://cs.uwaterloo.ca/journals/JIS/VOL29/Hadaway/had3.pdf)

For a street of length $n$ and spot $2\le j\le n$, set $r=n-j+1$. The count is

$$
L_{n,j}=\frac{j+1}{2j}(n+1)^{n-1}-r^r f_j(n),\qquad
f_j(n)=\frac{1}{2j}\sum_{h=1}^{j-1}
h^{h-1}(j-h)^{j-h-1}\binom{n}{h-1}\binom{n-h}{j-h-1}.
$$

The polynomial has degree $j-2$. Writing $c_j$ for its leading coefficient, the limiting probability is $(j+1)/(2j)-c_j e^{-j}$. Spot 1 is always lucky and its correction vanishes. [Combinatorial proof](PROOF.md)

## Verification

Run `python3 verify.py` in this directory. The independent last-arrival recurrence checks all 2,080 spot counts for streets of lengths 1 through 64. Direct parking checks all preference words through length 7. A separate sum over outcome permutations checks every spot through length 8. The verifier also tests the first-hole split, the binomial telescope and exact leading coefficients. [Verifier](verify.py)

The Lean theorem `conjecture_13` combines the exact count, the degree and positive leading coefficient of the rational correction polynomial, and the limiting probability. The count is over ordered preferences whose successful parking permutation places a car at its preferred spot. For each one-based spot $j=d+2$, `correction_eval` gives the explicit polynomial above and `conjecture_13_limit` identifies its limiting coefficient as `leading d`. The separate theorem `first_spot_count` covers $j=1$. The proof includes the circular count with a marked vacant spot, the cut to a linear street, and both interleaving decompositions. [Lean source](../../lean/SolvedConjectures/ButlerParking13.lean)

From the Lean project directory, run

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake env lean SolvedConjectures/ButlerParking13.lean
```

## Lean kernel output

The ordered verification run used Lean 4.37.0-rc1. This module compiled in 10.54 wall-clock seconds and the standalone Python verifier exited 0. The output of the axiom checks follows.

```text
'ButlerParking13.decomposition_of_splits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.FirstHole.holeSplit_of_fibers' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.conjecture_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.conjecture_13_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.conjecture_13_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.first_spot_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.success_iff_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.lucky_iff_greedy' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.parks_iff_suffix_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.fills_iff_prefix_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.Shuffle.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.Circle.square_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.Circle.cut_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.Circle.linear_word_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.Circle.marked_hole_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.count_of_first_hole' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.probability_limit_of_first_hole' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.probability_limit_of_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.hole_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.first_hole_subtraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.mean_last_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.binomial_telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.closed_probability_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.Greedy.execute_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.Greedy.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.ShortRun.deterministic' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.Parks.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.Parks.restrict_fills' depends on axioms: [propext, Quot.sound]
'ButlerParking13.hole_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.no_preference_for_hole' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.first_hole_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.luckyCount_by_outcome' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.parks_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.first_lucky' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.correction_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.correction_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ButlerParking13.correction_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
```
