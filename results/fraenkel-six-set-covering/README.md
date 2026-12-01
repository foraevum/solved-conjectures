# Six rational Beatty sets at arbitrary multiplicity

Let $B(p,r)=\{\lfloor nq/p\rfloor+r:n\in\mathbb Z\}$. Take a common denominator $q\ge3$, six distinct numerators $0<p_i<q$, and integer shifts $r_i$. Assume $\gcd(q,p_1,\ldots,p_6)=1$ and that no nonempty proper subset of the numerators has sum divisible by $q$.

The six-set classification states that every integer has the same covering multiplicity exactly when $q=63$ and, up to reordering, there is a unit $\delta$ and a residue $\gamma$ modulo 63 such that

$$p_j\equiv\delta 2^j,\qquad r_j\equiv\gamma-(2p_j)^{-1}\pmod{63},\qquad 0\le j<6.$$

With the first numerator and its shift normalized to 1 and 0, respectively, the ordered numerators are $(1,2,4,8,16,32)$ and the shifts are $(0,16,24,28,30,31)$. The multiplicity of each unit transform is $\sum_j p_j/63$ and can range from one through five.

The proposed congruence moduli $(2,4,8,16,32,64)$ and $(3,6,12,24,48,96)$ have reciprocal sums $63/64$ and $21/32$, respectively, so one residue class from each modulus would leave gaps in either case. The Beatty slopes in the normalized partition are $63/p_j$.

## Evidence and scope

The main Lean theorem `FraenkelSixSet.General.covering_fraenkel_six_integer` states the equivalence above for the integer sets defined by floors. Its modular form is `FraenkelSixSet.General.covering_fraenkel_six`. Both start with arbitrary admissible numerators and an arbitrary primitive denominator. [Lean source](../../lean/SolvedConjectures/FraenkelSixSet.lean)

The Fourier inequality forces at least one numerator to be a unit. After normalizing that numerator to 1, the inequality restricts the denominator to 75 possibilities. A finite search checks 47,078 magnitude sets and leaves 49 signed supports. A modular calculation rules out the 48 supports at periods 17, 19 and 23. The binary support at 63 remains, and its phases are unique up to common translation. The standalone verifier also checks the phases by a separate exact meet-in-the-middle search. [Proof](PROOF.md) · [Verifier](verify.py)

For a disjoint partition, `FraenkelSixSet.General.disjoint_fraenkel_six_integer` derives the period, the six exact numerators, and all five relative shifts from multiplicity one on the integers. In this theorem the proper-subsum condition follows from positivity and total numerator sum $q$.

The fixed-period theorem `FraenkelSixSet.period63_disjoint_cover` also gives an independent proof for multiplicity one. Summing the six floor indicators yields numerator sum 63. Counting overlap then forces the decreasing numerators to be $(32,16,8,4,2,1)$, with relative shifts $(0,62,60,56,48,32)$ measured from the largest row.

Tijdeman proved the six-sequence partition theorem in 2000. Graham and O'Bryant later proved sufficiency at arbitrary multiplicity for every number of sets in Theorem 4.2 and necessity through five sets in Theorem 4.7. The lab's six-set argument at arbitrary multiplicity combines a Fourier bound and a finite computation. [Tijdeman, *Fraenkel's conjecture for six sequences*](https://doi.org/10.1016/S0012-365X(99)00411-2) · [Graham and O'Bryant, Conjecture 1.4 and Theorems 4.2 and 4.7](https://mathweb.ucsd.edu/~ronspubs/05_02_fraenkel_tiling.pdf)

## Reproduce

From the repository root, run the following commands.

```sh
python3 results/fraenkel-six-set-covering/verify.py
cd lean
export PATH="$HOME/.elan/bin:$PATH"
lake env lean SolvedConjectures/FraenkelSixSet.lean
```

## Lean kernel output

The ordered verification run used Lean 4.37.0-rc1. This module compiled in 125.14 wall-clock seconds and the standalone Python verifier exited 0. The output of the axiom checks follows.

```text
'FraenkelSixSet.integer_beatty_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.hit_iff_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.normalized_partition' depends on axioms: [propext]
'FraenkelSixSet.normalized_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.unit_orbit_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.binary_modulus_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.baseMask_floor' depends on axioms: [propext, Classical.choice]
'FraenkelSixSet.translated_mask_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.period63_support_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.period63_disjoint_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.General.integer_floor_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.General.integerCover_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.General.sine_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.General.sine_ratio_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.General.grid_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.General.exists_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.General.small_neighbor' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.General.range_and_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.General.Phase.excluded_reject' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.General.Phase.impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.General.finite_elimination' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.General.covering_fraenkel_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.General.covering_fraenkel_six_integer' depends on axioms: [propext, Classical.choice, Quot.sound]
'FraenkelSixSet.General.disjoint_fraenkel_six_integer' depends on axioms: [propext, Classical.choice, Quot.sound]
```
