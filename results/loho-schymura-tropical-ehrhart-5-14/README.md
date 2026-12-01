# A tropical Ehrhart coefficient above its minor bound

For the four columns below, the first tropical minor is 2. The linear Ehrhart coefficient satisfies $6c_1(b)=-b^3+7b^2-6$, giving logarithmic growth 3. This violates Conjecture 5.14 at $i=1$. [Original statement](https://doi.org/10.1007/s40687-020-00228-1)

```text
1  2  2  2
0  0  1  1
1  1  1  2
```

[Proof](PROOF.md) · [Lean module](../../lean/SolvedConjectures/LohoSchymura514.lean) · [Independent verifier](verify.py)

Run `python3 verify.py` in this directory. It checks the symbolic count recurrence, the linear coefficient, and eight direct counts from the four generators using exact rational arithmetic.

The Lean proof `LohoSchymura514.conjecture_514_false` specializes the conjecture to dimension three, four generators, and coefficient index one. The module proves `count_is_ehrhart` for every integer scale, `ehrhart_unique` on the original scales $b^k$, and `coefficient_growth` for the limit over integer bases.
## Kernel verification

Lean `v4.37.0-rc1` exited 0. Wall time for this module in the ordered three-file check was 511.362 seconds on a busy shared machine. The independent Python verifier exited 0.

<details>
<summary>Exact output of all 10 axiom checks</summary>

```text
'LohoSchymura514.tropicalHull_iff_exponentiated' depends on axioms: [propext, Classical.choice, Quot.sound]
'LohoSchymura514.inHull_iff_dilate' depends on axioms: [propext, Classical.choice, Quot.sound]
'LohoSchymura514.inHull_iff_scaled_tropical' depends on axioms: [propext, Classical.choice, Quot.sound]
'LohoSchymura514.witness_minor' depends on axioms: [propext, Classical.choice, Quot.sound]
'LohoSchymura514.witness_hull' depends on axioms: [propext, Classical.choice, Quot.sound]
'LohoSchymura514.count_is_ehrhart' depends on axioms: [propext, Classical.choice, Quot.sound]
'LohoSchymura514.linear_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'LohoSchymura514.ehrhart_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'LohoSchymura514.coefficient_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'LohoSchymura514.conjecture_514_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
