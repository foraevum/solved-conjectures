# Broadcast domination on the truncated square tiling

At strength four, four periodic tower sets give densities $1/16,1/10,1/8,1/7$ for demands one through four, respectively. The last three strictly improve the bounds proposed in Conjecture 4.10. The first improves the upper bound in Theorem 4.9. [Published statements](https://doi.org/10.1007/s40687-026-00623-0)

For every positive integer strength $t$, every demand-one broadcast has lower density at least $1/|B_{t-1}|$, with $B_{t-1}$ the closed graph ball of radius $t-1$. This includes aperiodic sets and sets whose centered-window density fails to converge. The result supplies the lower bound in Conjecture 6.2 for its stated range $t\ge2$. At strength four and demand one, the certified interval for the optimum is $[1/17,1/16]$.

The [proof](PROOF.md) lists every tower rule and reception table and gives the boundary count for arbitrary broadcasts. The [Lean module](../../lean/SolvedConjectures/CervantesHarrisBroadcast.lean) uses the centered windows of the paper.

Run `python3 verify.py` in this directory with Python 3.10 or later. The standalone verifier enumerates balls in the infinite graph, checks every receiver class, counts each period's towers, and audits the window and core formulas at strengths 2 through 12. It requires no external packages.

## Lean declarations

All names below belong to `CervantesHarrisBroadcast`.

| Declaration | Result |
|---|---|
| `mem_ball_iff_walk`, `reception_eq_weighted_sum` | The finite graph balls have the usual walk semantics, and the reception count equals the total signal received. |
| `periodic_window_density` | Every square-periodic tower set has a centered-window density equal to its exact period-cell frequency. |
| `periodic_reception`, `periodic_broadcast` | Each of the four explicit tower sets meets its demand at every vertex. |
| `periodic_densities`, `periodic_upper_bounds` | The four frequencies are exactly $1/16,1/10,1/8,1/7$ and bound their respective optima from above. |
| `boundary_count`, `aperiodic_lower_density` | A finite-window covering inequality gives the reciprocal-ball lower bound for the lower density of every demand-one broadcast. |
| `optimalDensity_eq_minimum`, `conjecture_6_2` | The infimum agrees with an attained minimum whenever there is one. The reciprocal-ball lower bound holds for the optimum at every strength $t\ge2$. |
| `conjecture_4_10`, `strength_four_unit_interval` | All three published upper bounds hold strictly. The strength-four, demand-one optimum lies in $[1/17,1/16]$. |

The module prints the kernel dependencies of every declaration in the table.


## Verification record

The ordered Lean check exited 0 in 33.986 seconds of wall time. The standalone Python verifier exited 0.

<details>
<summary>Kernel output for the 13 declarations</summary>

```text
'CervantesHarrisBroadcast.periodic_window_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'CervantesHarrisBroadcast.mem_ball_iff_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
'CervantesHarrisBroadcast.reception_eq_weighted_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CervantesHarrisBroadcast.boundary_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'CervantesHarrisBroadcast.aperiodic_lower_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'CervantesHarrisBroadcast.optimalDensity_eq_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CervantesHarrisBroadcast.conjecture_6_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CervantesHarrisBroadcast.strength_four_unit_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'CervantesHarrisBroadcast.periodic_reception' depends on axioms: [propext, Classical.choice, Quot.sound]
'CervantesHarrisBroadcast.periodic_broadcast' depends on axioms: [propext, Classical.choice, Quot.sound]
'CervantesHarrisBroadcast.periodic_densities' depends on axioms: [propext, Classical.choice, Quot.sound]
'CervantesHarrisBroadcast.periodic_upper_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'CervantesHarrisBroadcast.conjecture_4_10' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
