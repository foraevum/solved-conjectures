# Squared cycles and the k-cut complex

For $k\ge4$ and $n\ge2k+3$, the cut complex of the squared cycle is homotopy equivalent to a wedge of $\binom{n-1}{k-1}-n(2^{k-1}-1)$ spheres of dimension $n-k-1$. For example, $(n,k)=(11,4)$ gives 43 six-dimensional spheres. [Conjecture 4.3](https://arxiv.org/html/2406.01979v2#S4)

The [mathematical proof](PROOF.md) derives the collapse sequence and the sphere count. The [Lean module](../../lean/SolvedConjectures/ChauhanCutComplex43.lean) proves the full conjecture as `SquaredCycleCut.conjecture_4_3`. It constructs a homotopy equivalence from the realization of the graph-defined cut complex to a wedge of ordinary unit spheres. The proof uses an infinite-parameter argument for $k\ge13$ or $n\ge2k+8$ and kernel-checked certificates for the 45 remaining pairs.

Run `python3 verify.py` in this directory with Python 3.10 or later. The standalone verifier builds the graph, classifies dual faces, checks every indicated dual and primal free pair, and computes the reduced Euler characteristic. Its second sequence leaves a cone with the predicted number of top simplices attached along their boundaries. It covers all 16 pairs with $4\le k\le7$ and $2k+3\le n\le2k+6$. It also checks 20,395 rooted marked ridges across all 45 pairs with $4\le k\le12$ and $2k+3\le n\le2k+7$. The exceptional orbit at $(13,5)$ is handled in three rounds of 92, 92, and 11 removals. It requires no input files or third-party packages.


## Lean declarations

The declarations below belong to `SquaredCycleCut`.

| Declaration | Result |
|---|---|
| `dual_cut_iff`, `cut_pure_dimension` | The dual consists of sets whose every $k$-subset is connected. The cut complex has pure dimension $n-k-1$. |
| `connected_iff_shortGaps`, `cyclic_gap_classification` | Short internal gaps characterize connected induced subgraphs after cutting at an exterior gap. |
| `dual_card_sharp_upper`, `upper_face_is_cyclic_interval`, `upper_level_count` | Every dual face has at most $k+1$ vertices. There are exactly $n$ such top faces, all cyclic intervals. |
| `connected_level_count`, `cut_reduced_euler` | Exactly $n2^{k-1}$ dual faces have cardinality $k$. The signed Euler characteristic of the cut complex equals the conjectured sphere count. |
| `collapse_interval_layer_exact`, `merged_three_free`, `merged_four_free` | All cyclic intervals collapse with their specified private ridges. A merged internal gap of length three or four determines the possible completions. |
| `collapse_connected_layer_codes`, `collapse_connected_layer`, `cut_equivalent_full_skeleton` | The dual collapses to faces of size below $k$. The original realization is homotopy equivalent to a complex containing the full $(n-k-1)$-skeleton. |
| `FreePair.homotopyEquiv`, `DualCollapses.primal_equivalence` | An elementary collapse induces a geometric homotopy equivalence, and dual collapse sequences induce equivalences on the primal complexes. |
| `cut_bouquet_of_marked_order`, `large_cycle_bouquet` | A ranked order of private extensions peels the extra primal simplices, leaving a cone and top simplices attached along their boundaries. |
| `bouquetRealizationHomeo`, `large_cycle_homotopy_type` | The simplicial bouquet is homeomorphic to the ordinary coordinate sphere wedge. This gives the exact geometric result for $n\ge2k+8$. |
| `MarkedCode.private_coface_long_word`, `long_word_homotopy_type` | Long words have a private extension even in the narrow exterior range. This proves the geometric statement for every $k\ge13$. |
| `marked_private_order_thirteen_five` | The exceptional 13-vertex case has a three-round rank certificate for all 195 actual marked ridges. |
| `marked_order_bounded`, `conjecture_4_3` | The 44 regular bounded cases, the exceptional rank certificate, and the two infinite ranges give the stated homotopy equivalence for all admissible parameters. |
| `FirstCase.first_case_sphere_wedge` | At $(n,k)=(11,4)$ the realization is homotopy equivalent to a wedge of 43 six-spheres. |

## Verification record

The ordered Lean check exited 0 in 280.944 seconds of wall time. The standalone Python verifier exited 0.

<details>
<summary>Kernel output for the 81 declarations</summary>

```text
'SquaredCycleCut.dual_card_sharp_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.cut_contains_full_lower_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.sphere_count_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.dual_cut_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.lower_dual_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.cut_pure_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.FreePair.dual' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.vertexHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.FreePair.homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.skeleton_of_dual_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.interval_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.unique_interval_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.interval_free_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.interval_primal_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.DualCollapses.primal_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.cut_reaches_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.dual_degree_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.at_most_four_neighbors' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.connected_iff_shortGaps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.cyclic_gap_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.upper_face_order_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.upper_face_is_cyclic_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.connected_completion_fills_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.merged_four_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.merged_three_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.upper_level_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.collapse_interval_layer_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.collapse_interval_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.collapse_by_marked_ridge_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.collapse_by_ridge_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.connected_level_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.selectedPivot_of_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.MarkedCode.punctured' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.point_far_from_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.compact_marked_private_coface' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.word_ridge_private_coface' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.marked_private_coface_above_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.PuncturedCode.private_coface' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.collapse_connected_layer_codes' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.collapse_connected_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.cut_equivalent_full_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.reducedEuler_sum_faces' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.FreePair.reducedEuler_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.DualCollapses.reducedEuler_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.DualCollapses.realization_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.peel_excess_ranked' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.peel_excess_simplices' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.reducedEuler_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.reducedEuler_cone_facets' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.cut_reduced_euler' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.reducedEuler_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.expanded_cut_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.cut_euler_sphere_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.ConeBouquet.conedBasesEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.ConeBouquet.conedBaseBouquet' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.ConeBouquet.uniformConeBouquet' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.cut_bouquet_of_primal_peel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.cut_bouquet_of_primal_extensions' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.marked_order_of_private' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.cut_bouquet_of_marked_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.large_cycle_bouquet' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.MarkedCode.rotation' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.marked_private_from_rooted' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.SolvedConjectures.ChauhanCutComplex43.0.SquaredCycleCut.radialHomeo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.SolvedConjectures.ChauhanCutComplex43.0.SquaredCycleCut.carrier_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SquaredCycleCut.bouquetRealizationHomeo' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.large_cycle_homotopy_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.nextOccupied_pair_ridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.narrow_leftmost_private' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.MarkedCode.private_coface_long_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.long_word_homotopy_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.SolvedConjectures.ChauhanCutComplex43.0.SquaredCycleCut.broad_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SquaredCycleCut.marked_private_order_thirteen_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.SolvedConjectures.ChauhanCutComplex43.0.SquaredCycleCut.Narrow.rooted_of_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.SolvedConjectures.ChauhanCutComplex43.0.SquaredCycleCut.Narrow.order_of_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.SolvedConjectures.ChauhanCutComplex43.0.SquaredCycleCut.Narrow.checks_of_quick' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.SolvedConjectures.ChauhanCutComplex43.0.SquaredCycleCut.Narrow.quick_of_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SquaredCycleCut.marked_order_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.conjecture_4_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.FirstCase.first_case_sphere_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquaredCycleCut.cut_euler_of_upper_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
