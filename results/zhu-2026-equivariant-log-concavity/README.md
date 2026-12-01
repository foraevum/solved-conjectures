# Counterexamples to Zhu's equivariant log-concavity conjecture

For $n=20$, block cap $m=6$ and degree $d=15$, the adjacent tensor product contains four copies of sign and the central square contains one. The equivariant injection required by Conjecture 4.3 is impossible. Every odd $k\ge5$ gives another counterexample with $n=k^2-1$, $d=n-k$ and any $k+1\le m\le n$. The sign multiplicities there are one in the source and zero in the target. [Zhu, *Plethysm and orbit harmonics*](https://arxiv.org/html/2602.12623v1#S4)

In the bounded-partition permutation model, `finite_sign_multiplicities` proves the dimensions 1 and 4, `finite_sign_deficit` gives the difference $-3$, and `finite_not_log_concave` rules out the injection. The theorem `finite_sign_formula` also identifies both dimensions with their signed cycle-index values. Theorems `square_sign_zero`, `full_sign_line` and `family_not_log_concave` prove the two multiplicities and the failure of injectivity throughout the infinite family. [Lean proof](../../lean/SolvedConjectures/ZhuEquivariant43.lean)

Zhu's Proposition 3.29 identifies the partition representations in Lean with the graded pieces of the orbit-harmonics ring. The written proof applies this identification and explains both finite counts. [Proof](PROOF.md)

Run the standalone verifier from this directory with Python 3.10 or later. It exhausts incidence-matrix orbits for $n=20$ and for the first family member $k=5$. [Python verifier](verify.py)

```sh
python3 verify.py
```

From the repository's `lean` directory, check the formal proofs with the pinned environment.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake env lean SolvedConjectures/ZhuEquivariant43.lean
```

## Kernel verification

Lean 4.37.0-rc1 checked this module in 83.630 seconds of wall time, including Lake startup. The standalone Python verifier exited 0.

Exact output from the axiom declarations follows.

```text
'ZhuEquivariant43.simple_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.finite_witness_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.sameBlocks_iff' depends on axioms: [Classical.choice, Quot.sound]
'ZhuEquivariant43.gridSign' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.zero_of_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.square_sign_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.fullVector_isSign' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.full_sign_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.family_parameters' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.family_no_injection' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.family_not_log_concave' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.signedCoefficient_sublists' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.stabilizer_sign_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.finite_cycle_index_numerators' depends on axioms: [propext]
'ZhuEquivariant43.finite_cycle_index_values' depends on axioms: [propext]
'ZhuEquivariant43.finite_deficit' depends on axioms: [propext]
'ZhuEquivariant43.admissible_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.evenStabilizer_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.signSpaceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.finrank_signSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.signRank_le_of_injection' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.occupied_sign_via_holes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.holeGood_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.contributingEquivHoles' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.finrank_signSpace_holes' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.SolvedConjectures.ZhuEquivariant43.0.ZhuEquivariant43.FiniteWitness.square_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.SolvedConjectures.ZhuEquivariant43.0.ZhuEquivariant43.FiniteWitness.rect_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ZhuEquivariant43.FiniteWitness.square_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.FiniteWitness.rect_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.FiniteWitness.square_orbit_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.FiniteWitness.rectangle_orbit_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.finite_sign_multiplicities' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.finite_sign_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.finite_sign_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZhuEquivariant43.finite_not_log_concave' depends on axioms: [propext, Classical.choice, Quot.sound]
```
