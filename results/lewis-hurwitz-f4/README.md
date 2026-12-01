# Duro's Question 4.17: infinitely many additional degrees

Let $D(n)$ count the zero-free columns of the ordinary complex character table of $S_n$. There are infinitely many $n$ outside the family in Duro's Corollary 4.16 for which $D(n)=1$. Thus every nonidentity conjugacy class of $S_n$ has a zero in some irreducible character. This answers the infinitude part of Question 4.17. [Duro, §4](https://link.springer.com/article/10.1007/s11139-025-01311-3)

Start at $(u,s)=(25,9)$, replace $(u,s)$ by $(3u+8s,u+3s)$ at each step, and set $n=s^2+1$. The first four degrees are $82$, $2705$, $91810$, and $3118757$. The proof uses a 3-core, a staircase of size $n-4$, and a specific hook character that vanishes on a double transposition. [Proof](PROOF.md)

**Lean coverage.** The theorem `DuroPell.infinitely_many_degrees` proves that infinitely many distinct degrees satisfy all the arithmetic witnesses, including the exact binomial trace zero and the failure of both triangular tests. The classification of possible zero-free columns, the core bounds, and the identification of hook characters with exterior powers enter the written proof through the cited literature. [Lean source](../../lean/SolvedConjectures/LewisHurwitzF4.lean)

From the repository root, run the Python check with standard-library Python 3.8 or later.

```sh
python3 results/lewis-hurwitz-f4/verify.py
```

It checks 64 terms and an explicit cover of the nonidentity columns at $n=82$. To check the infinite arithmetic theorem, run the following in the repository's `lean` directory.

```sh
lake env lean SolvedConjectures/LewisHurwitzF4.lean
```

## Lean verification

The module compiled in 674.82 seconds of wall time in the sequential verification run. The standalone Python verifier exited 0. Lean printed the following axiom audit.

```text
'DuroPell.square_hook_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'DuroPell.degree_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'DuroPell.witness_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
'DuroPell.degree_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'DuroPell.infinitely_many_degrees' depends on axioms: [propext, Classical.choice, Quot.sound]
```
