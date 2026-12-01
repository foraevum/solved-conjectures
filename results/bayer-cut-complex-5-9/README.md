# A grid cut complex with a disconnected link

The 10-cut complex of the 3 by 5 grid has no shelling. The link of the last column consists of two disjoint paths, each with two edges. This grid falls inside the parameter range of Conjecture 5.9 in version 1 of [Topology of Cut Complexes II](https://arxiv.org/pdf/2407.08158v1).

[Proof](PROOF.md) · [Lean module](../../lean/SolvedConjectures/BayerCutComplex59.lean) · [Independent verifier](verify.py)

Run `python3 verify.py` in this directory. The verifier constructs all 1,890 facets from the grid, extracts the link, and checks all 24 orders of its edges. It uses the Python standard library.

The Lean theorem `BayerCutComplex59.conjecture_59_counterexample` proves both parameter inequalities and nonshellability of the grid's cut complex. The exact link is `BayerCutComplex59.column_link`. The module audits these theorems with `#print axioms`.
## Kernel verification

Lean `v4.37.0-rc1` exited 0. Wall time for this module in the ordered three-file check was 114.159 seconds on a busy shared machine. The independent Python verifier exited 0.

<details>
<summary>Exact output of all 6 axiom checks</summary>

```text
'BayerCutComplex59.facets_above_column' depends on axioms: [propext, Classical.choice, Quot.sound]
'BayerCutComplex59.column_link' depends on axioms: [propext, Classical.choice, Quot.sound]
'BayerCutComplex59.not_shellable_of_separated_cofacets' depends on axioms: [propext, Classical.choice, Quot.sound]
'BayerCutComplex59.column_link_not_shellable' depends on axioms: [propext, Classical.choice, Quot.sound]
'BayerCutComplex59.grid_cut_not_shellable' depends on axioms: [propext, Classical.choice, Quot.sound]
'BayerCutComplex59.conjecture_59_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
