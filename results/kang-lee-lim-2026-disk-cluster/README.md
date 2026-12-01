# Single-lamination cluster variables in a disk

For an arc in any triangulated unpunctured disk with one lamination curve of weight one, set the initial mutable variables to 1 and the frozen variable to $q$. The resulting polynomial has positive constant term and all its complex zeros are strictly negative real numbers. Its coefficients are log-concave and unimodal. Kang, Lee and Lim prove disk unimodality in Theorem 14 of v4 and ask for log-concavity in Conjecture 1. [Paper, §5.1](https://arxiv.org/html/2508.04396v4#S5.SS1)

The Lean statement quantifies over arbitrary recursive polygon triangulations and contiguous cuts. It proves the root and coefficient conclusions and identifies the normalized Ptolemy polynomial of every interior target with the shear-weighted fence sum, up to its explicit Laurent monomial. It also proves the continuant recurrence for alternating shear runs. The identification with geometric cluster mutation uses Fomin and Thurston's normalized lambda lengths. [Proof and scope](PROOF.md) · [Lean source](../../lean/SolvedConjectures/KangLeeLim2026.lean)

Run from the repository root with Python 3, using the standard library.

```sh
python3 results/kang-lee-lim-2026-disk-cluster/verify.py
```

The verifier compares seed mutation, polygon transfer and weighted fence ideals, including every shear and the minimum Laurent exponent, on **62,299** triples through octagons. It then checks **745,472** strip/cut pairs through 16 vertices. Exact Sturm counts and Newton inequalities cover **124,389 distinct polynomials** across the enumerations and example reconstructions. Example 6's printed coefficient list fails log-concavity, while its depicted disk gives $5+22q+26q^2+8q^3$. [Verifier](verify.py)

Run the Lean check from the repository's `lean` directory.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake env lean SolvedConjectures/KangLeeLim2026.lean
```

The command exits successfully. All 19 public theorems print axiom reports using only subsets of `propext`, `Classical.choice` and `Quot.sound`.

## Kernel verification

Lean 4.37.0-rc1 checked this module in 112.410 seconds of wall time, including Lake startup. The standalone Python verifier exited 0.

Exact output from the axiom declarations follows.

```text
'KangLeeLim2026.shear_configurations' does not depend on any axioms
'KangLeeLim2026.matching_equals_polygon_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'KangLeeLim2026.triangulation_matching_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'KangLeeLim2026.disk_cluster_variable_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'KangLeeLim2026.matching_transfer' depends on axioms: [propext]
'KangLeeLim2026.matching_transfer_word' depends on axioms: [propext, Quot.sound]
'KangLeeLim2026.continuant_transfer' depends on axioms: [propext]
'KangLeeLim2026.mixed_shears' depends on axioms: [propext]
'KangLeeLim2026.shear_run' depends on axioms: [propext, Quot.sound]
'KangLeeLim2026.update_swap' depends on axioms: [propext]
'KangLeeLim2026.polygon_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'KangLeeLim2026.update_eq_normalized_ptolemy' depends on axioms: [propext, Classical.choice, Quot.sound]
'KangLeeLim2026.triangulation_arc_is_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
'KangLeeLim2026.disk_nonreal_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'KangLeeLim2026.disk_constant_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'KangLeeLim2026.disk_roots_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'KangLeeLim2026.disk_coefficient_minors' depends on axioms: [propext, Classical.choice, Quot.sound]
'KangLeeLim2026.disk_log_concave' depends on axioms: [propext, Classical.choice, Quot.sound]
'KangLeeLim2026.disk_unimodal' depends on axioms: [propext, Classical.choice, Quot.sound]
```
