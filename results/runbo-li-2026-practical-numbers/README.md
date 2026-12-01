# A divisor-sum obstruction at every multiple of 30

For all positive integers $m$ and $q$, the number $q^{30m}+2$ is nonpractical. Thus at each positive multiple of 30 the set of bases in Conjecture 1.1 is empty. [Original paper](https://doi.org/10.7546/nntdm.2026.32.3.544-555)

For every $h\ge1$ and each $C\in\{3^h,5^h\}$, the construction gives infinitely many practical bases $q$ such that $q^C$ and $q^C+2$ are both practical. At $h=1$, the base $q=4$ works for both exponents, with shifted powers 66 and 1,026.

[Proof](PROOF.md) · [Lean module](../../lean/SolvedConjectures/RunboLi2026Practical.lean) · [Independent verifier](verify.py)

Run `python3 verify.py` in this directory. It exhausts the even residue classes needed for the negative result, then checks the seed, factor bounds, and modular orders for the two positive families. It uses the Python standard library.

The Lean module proves `PracticalPowers.multiple_of_thirty` for every positive base, `PracticalPowers.conjecture_11_false` for the original infinitude assertion, and `PracticalPowers.positive_prime_power_families` for the two positive families.
## Kernel verification

Lean `v4.37.0-rc1` exited 0. Wall time for this module in the ordered three-file check was 3152.479 seconds on a busy shared machine. The independent Python verifier exited 0. The compiler also reported four unused simplifier arguments in a proof.

<details>
<summary>Exact output of all 16 axiom checks</summary>

```text
'PracticalPowers.tower_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'PracticalPowers.tower_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'PracticalPowers.even_small_divisors' depends on axioms: [propext, Classical.choice, Quot.sound]
'PracticalPowers.thirtieth_power_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'PracticalPowers.multiple_of_thirty' depends on axioms: [propext, Classical.choice, Quot.sound]
'PracticalPowers.dense_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PracticalPowers.practical_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
'PracticalPowers.power_two_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
'PracticalPowers.power_two_practical' depends on axioms: [propext, Classical.choice, Quot.sound]
'PracticalPowers.seed_nine_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
'PracticalPowers.seed_thirty_five_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
'PracticalPowers.four_cubic_and_quintic' depends on axioms: [propext, Classical.choice, Quot.sound]
'PracticalPowers.conjecture_11_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'PracticalPowers.positive_prime_power_families' depends on axioms: [propext, Classical.choice, Quot.sound]
'PracticalPowers.infinite_bases_of_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'PracticalPowers.prime_power_indices' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
