# Cograph zombie damage and path burning

| Game | Result |
| --- | --- |
| Geodesic zombie, one survivor | For a connected cograph without a universal vertex, optimal damage is the sum of the two smallest co-component deficits. A deficit is the minimum number of strict internal nonneighbors of a vertex. |
| Alternating path burning, Burner starts | The path on t(t+1)/2+2 vertices takes exactly t rounds for every even t at least 4. Question 22 predicts t+1. The first example is the 12-vertex path. |

**Tier 1 (bulletproof) for Conjecture 20 on finite connected induced-$P_4$-free graphs without a universal vertex.** `p4Free_iff_no_pathGraph_embedding` identifies the forbidden induced path with Mathlib's graph embedding. `p4Free_iff_isCograph` constructs a reduced cotree on the original vertices, including an empty root for the null graph. `p4Free_join_coComponents` identifies the root parts, and `zombieDamage_eq_two_smallest` gives the damage using two distinct co-components, including when their deficits tie.

[Proofs of both results](PROOF.md) · [Lean module](../../lean/SolvedConjectures/DavilaCographZombie.lean)

Run the independent finite checks with `python3 verify.py` on Python 3.10 or later. The script uses only the standard library. It solves both minimax thresholds on 1,141 eligible unlabelled cographs through order 10. It solves the burning game on paths of orders 12 and 23 and checks the block construction against every legal second move for all even t from 4 through 40.

The pursuit target appears in [Conjecture 20 of the zombie damage paper](https://arxiv.org/html/2607.16382v1#S7). The path proposal appears in [Question 22 of the burning game paper](https://arxiv.org/html/2409.11328v2#S5).

Run the Lean check from the repository's `lean` directory.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake env lean SolvedConjectures/DavilaCographZombie.lean
```

## Kernel verification

Lean 4.37.0-rc1 checked the module in 1.58 seconds of wall time, including Lake startup. Both the Lean command and the independent Python verifier exited 0.

```text
'DavilaCographZombie.p4Free_iff_no_pathGraph_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.InducedP4.distinct' does not depend on any axioms
'DavilaCographZombie.seinsche' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.P4Free.induce' depends on axioms: [propext, Quot.sound]
'DavilaCographZombie.isCograph_of_p4Free' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.Cotree.p4Free_induce' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.p4Free_iff_isCograph' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.p4Free_join_coComponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.davila_conjecture_20_p4Free' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.zombieDamage_eq_two_smallest' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.deficit_eq_order_sub_maxDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.forces_iff_geodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.root_parts_eq_coComponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.canForce_iff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.davila_conjecture_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.near_one_iff_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.coherent_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.coherent_ignite' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.ignite_current' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.even_family_wins' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.even_family_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.question22_even_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.path_twelve' depends on axioms: [propext, Classical.choice, Quot.sound]
```
