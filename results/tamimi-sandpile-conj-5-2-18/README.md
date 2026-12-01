# The sandpile group of a two-apex path join

Let the two vertices of a complete graph each be adjacent to every vertex of an n-vertex path. Under the hypothesis that n or n + 2 is prime, its sandpile group is cyclic for every positive n except 2 and 3. The cyclic group has order (n + 2)Uₙ, where U₀ = 0, U₁ = 1 and Uₙ₊₂ = 4Uₙ₊₁ − Uₙ.

| Path order | Reduced Smith diagonal | Sandpile group |
| --- | --- | --- |
| 1 | 1, 3 | ℤ/3 |
| 2 | 1, 4, 4 | ℤ/4 × ℤ/4 |
| 3 | 1, 1, 5, 15 | ℤ/5 × ℤ/15 |

The full invariant factors can also be calculated without testing primality. Put L = n + 2, D = Uₙ, B = (L + D)/2 and g = gcd(L,B). The two final Smith entries are g and LD/g. The other n − 1 entries equal 1. At n = 6, for example, L = 8, D = 780 and g = 2, giving ℤ/2 × ℤ/3120.

[Proof and formal statements](PROOF.md) · [Lean module](../../lean/SolvedConjectures/TamimiSandpile5218.lean) · [Original conjecture, §5.2](https://repository.essex.ac.uk/33230/)

Run `python3 verify.py` for an independent check. It computes Smith diagonals from the graph for all path orders through 64, recomputes all minors at orders 1, 2 and 3, and checks the arithmetic criterion on the 544 prime-family indices through 2000.

## Lean verification

The module compiled in 2029.93 seconds of wall time in the sequential verification run. The standalone Python verifier exited 0. Lean printed the following axiom audit.

```text
'TamimiArithmetic.prime_coprime' depends on axioms: [propext, Classical.choice, Quot.sound]
'TamimiSandpile.splitEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'TamimiSandpile.delta_eq_U' depends on axioms: [propext, Quot.sound]
'TamimiSandpile.boundary_types' depends on axioms: [propext, Classical.choice, Quot.sound]
'TamimiSandpile.boundary_noncyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
'TamimiSandpile.prime_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'TamimiSandpile.prime_cyclic_and_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'TamimiSandpile.prime_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'TamimiSandpile.one_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'TamimiSandpile.cyclic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TamimiSandpile.twice_border' depends on axioms: [propext, Classical.choice, Quot.sound]
'TamimiSandpile.invariant_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
```
