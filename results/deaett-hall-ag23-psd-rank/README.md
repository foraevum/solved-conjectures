# Affine plane of order three: minimum PSD rank 15

The incidence graph of the nine points and twelve lines of the affine plane of order three has minimum positive semidefinite rank 15 over both the real and complex numbers. The [proof](PROOF.md) gives the lower bound, the rational matrix attaining it, and an obstruction to a rational Euclidean factorization of that specific matrix.

[The Lean module](../../lean/SolvedConjectures/DeaettHallAG23.lean) contains two explicit certificates. The lab matrix has a rational factorization with positive diagonal weights. A second matrix with the same graph has a rational Euclidean Gram factor with fifteen rows. The distinction matters because a fifteen-by-fifteen principal minor of the lab matrix has nonsquare determinant 10/7.

Run the standalone checker with Python 3.

```sh
python3 verify.py
```

It reconstructs the lab matrix from the affine coordinates and residual vectors, computes both ranks by rational elimination, checks all 210 unordered off-diagonal positions in each matrix and tests all 512 binary point colorings.

The Lean theorems `question_5_3`, `real_minimum_psd_rank` and `complex_minimum_psd_rank` establish the faithful complex representation and both minimum-rank statements. `incidenceGraph_adj` identifies adjacency in the finite simple graph, and `lab_no_rational_factor` verifies the obstruction for the original matrix. From the Lean project directory, run

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake env lean SolvedConjectures/DeaettHallAG23.lean
```

## Lean kernel output

The ordered verification run used Lean 4.37.0-rc1. This module compiled in 23.26 wall-clock seconds and the standalone Python verifier exited 0. The output of the axiom checks follows.

```text
'DeaettHallAG23.affine_incidence' does not depend on any axioms
'DeaettHallAG23.all_affine_lines' depends on axioms: [propext, Quot.sound]
'DeaettHallAG23.incidenceGraph_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.lab_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.alternate_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.lab_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.lab_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.lab_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.lab_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.alternate_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.alternate_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.alternate_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.alternate_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.lab_real_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.lab_no_rational_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.lab_rank_over' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.lab_psd_over' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.lab_support_over' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.alternate_gram_over' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.alternate_rank_over' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.alternate_psd_over' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.alternate_support_over' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.monochromatic_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.question_5_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.real_minimum_psd_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeaettHallAG23.complex_minimum_psd_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
```
