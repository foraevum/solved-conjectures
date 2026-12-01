# Three simplices contradict Conjecture 1

Conjecture 1 asserts uniqueness of a reflexive simplex with the integer decomposition property (IDP) for a prescribed multiplicity vector and a prescribed divisibility poset other than an antichain. Three four-dimensional simplices give the same data and have different normalized volumes. [Published conjecture, *The Integer Decomposition Property and Weighted Projective Space Simplices*, Integers 24 (2024), A60, p. 10](https://math.colgate.edu/~integers/y60/y60.pdf#page=10)

For each weight vector $q$ below, take the simplex with vertices $-q,e_1,e_2,e_3,e_4$ in the standard lattice. In increasing support order, the strict divisibility pairs are exactly $(1,3),(1,4),(2,4)$ and every weight occurs once.

| Weights | Normalized volume | $h^*$-vector |
| --- | ---: | --- |
| $(2,9,24,36)$ | 72 | $(1,16,38,16,1)$ |
| $(5,9,30,45)$ | 90 | $(1,19,50,19,1)$ |
| $(4,15,40,60)$ | 120 | $(1,26,66,26,1)$ |

The same four-label poset has at least two realizations in every dimension $a+3$, for $a\ge1$. For each $s\in\{2,4\}$, set $t=1+as$ and use $a$ copies of $s$ followed by $3t,8t,12t$. Both supports have multiplicities $(a,1,1,1)$, and their volumes are $24(1+2a)$ and $24(1+4a)$. A separate construction retains three realizations in higher dimensions by adding a greatest label. [Proof and geometric interpretation](PROOF.md)

## Reproduce the finite certificates

From this directory, run the following with Python 3.6 or later. It uses only the standard library.

```sh
python3 verify.py
```

The program reconstructs all 282 lattice points in the three fundamental boxes, certifies their height-one decompositions, and checks the 144 base decompositions used by the four-label lift. Its final line is `PASS: 282 box points and 144 chart decompositions`. The period identity and transport argument that extend these finite checks to arbitrary $a$ are in the [proof](PROOF.md).

## Lean formalization

The declarations below are in the `BraunSolus2024` namespace of the [Lean module](../../lean/SolvedConjectures/BraunSolus2024.lean).

| Declaration | Statement |
| --- | --- |
| `three_four_dimensional_counterexamples` | The three base realizations and their pairwise inequivalence |
| `counterexamples_in_every_dimension`, `uniqueness_fails` | Two realizations with the same four labels in each dimension at least four, contradicting uniqueness |
| `inDilation_iff_barycentric`, `boxIDP_iff_idp` | Equivalence of the finite box criterion with decomposition of every Cartesian lattice point in every dilation |
| `cone_normal_form`, `fromBox_mass`, `hStar_coeff` | Unique box remainder, its grading, and the coefficients of the Ehrhart numerator |
| `fourLabelData_realizes` | The specified multiplicities and the complete strict divisibility relation on the sorted support |
| `appendVolume_height`, `appendVolume_lattice_idp` | Appending copies of the old volume preserves IDP through the stated box-height formula |

In the fixed four-label family, the Lean parameter `m` is $a-1$. From this directory, check the module against Lean 4.37.0-rc1 and the repository's Mathlib cache with

```sh
cd ../../lean
export PATH="$HOME/.elan/bin:$PATH"
lake env lean SolvedConjectures/BraunSolus2024.lean
```

The module prints axiom dependencies for all 40 public theorems. Each of the three main conclusions uses exactly `propext`, `Classical.choice`, and `Quot.sound`.
