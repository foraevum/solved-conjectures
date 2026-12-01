# Packing 2413

<kbd>DISPROVED · LEAN 4 VERIFIED</kbd>

Presutti and Stromquist's Conjecture 10.1 proposes that a particular recursive four-segment measure maximizes the density of 2413 and gives a decimal for the optimum. A polygon with five rational vertices already exceeds that decimal. A 68-vertex polygon gives the stronger lower bound
\[
\delta(2413)\ge \frac{418882973197027777897099}{3999266308342047333395184}
>0.1047399550070677.
\]

| Construction | Exact limiting density |
| --- | ---: |
| Five-vertex polygon | $27925162559/266617252625$ |
| 68-vertex polygon | $418882973197027777897099/3999266308342047333395184$ |
| Lifts of a 512-entry permutation | $299841229/2862792864$ |

For ordinary permutations, `packing_limit_lower_bound` states that any limit of the maximum density at length $n$ is at least $299841229/2862792864$. The two polygon theorems, `five_first_hit_density` and `sixtyEight_first_hit_density`, give the exact probabilities as sums of normalized counts of labelled samples.

**Benchmark correction.** Section 10's printed parameters and its area equation cannot hold simultaneously. Fixing the displayed coordinates and enforcing the continuous join gives a rate above the conjecture’s printed upper endpoint and below 0.1047363 in Lean. Rational quadrature narrows it to $(0.10473612,0.10473621)$. All three constructions beat this interpretation as well. Extending the second pure interval gives right derivative $d(b-a)^3>0$ for a profile of the proposed shape, where $d$ is its recursive density. The exact maximum remains undetermined by these results. [Proof and certificates](PROOF.md)

Run the checks from the repository root with Python 3 and the project's cached Lean 4.37.0-rc1 toolchain.

```sh
python3 results/presutti-stromquist-2413/verify.py
export PATH="$HOME/.elan/bin:$PATH"
cd lean
lake env lean SolvedConjectures/PresuttiStromquist2413.lean
```

The Python verifier counts each polygon three ways, checks box isolation, counts the 512-point permutation and its weighted 300-run template, and certifies the tighter numerical interval above. The Lean module uses exact finite samples for the substitution law and the paper’s integral functional for the derivative. The proof connects planar sampling to ordinary permutation density and proves weak convergence of the perturbed measures. [Python verifier](verify.py) · [Lean source](../../lean/SolvedConjectures/PresuttiStromquist2413.lean)

Cathleen Battiste Presutti and Walter Stromquist, “Packing rates of measures and a conjecture for the packing density of 2413,” in *Permutation Patterns*, London Mathematical Society Lecture Note Series 376, Cambridge University Press, 2010, pp. 287–316. Conjecture 10.1 is on p. 316. [DOI 10.1017/CBO9780511902499.015](https://doi.org/10.1017/CBO9780511902499.015)

<details>
<summary>Lean kernel axiom audit (87 declarations)</summary>

```text
'PresuttiStromquist2413.isSimple_2413' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.num_eq_weighted_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.substitution_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.equalWeights_num' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.level_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.fourth_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.selfSimilar_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.levels_y_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.levels_position_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.full_mass_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.selfSimilar_density_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FiniteWitness.rankBy_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.rational_replication' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.rational_replication_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.rational_level_template' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.selfSimilar_ordinary_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.RunTemplate.rows_length' does not depend on any axioms
'PresuttiStromquist2413.RunTemplate.ofFn_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.RunTemplate.perm_val' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.RunTemplate.fourth_template' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.RunTemplate.weight_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.RunTemplate.num_template_from_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.RunTemplate.rangeTriple_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FourSegment.seven_color_pairs' depends on axioms: [propext, Classical.choice]
'PresuttiStromquist2413.FourSegment.five_admissible' does not depend on any axioms
'PresuttiStromquist2413.FourSegment.five_cross_count' depends on axioms: [propext]
'PresuttiStromquist2413.FourSegment.five_rate_den' depends on axioms: [propext]
'PresuttiStromquist2413.FourSegment.five_vertex_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FourSegment.sixtyEight_admissible' does not depend on any axioms
'PresuttiStromquist2413.FourSegment.sixtyEight_cross_count' depends on axioms: [propext]
'PresuttiStromquist2413.FourSegment.sixtyEight_rate_den' depends on axioms: [propext]
'PresuttiStromquist2413.FourSegment.sixtyEight_vertex_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FourSegment.crossCount_eq_successfulSampleCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.FourSegment.strip_noGaps' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FourSegment.box_dichotomy' does not depend on any axioms
'PresuttiStromquist2413.FourSegment.five_geometry' depends on axioms: [propext]
'PresuttiStromquist2413.FourSegment.sixtyEight_geometry' depends on axioms: [propext]
'PresuttiStromquist2413.FourSegment.five_limiting_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FourSegment.sixtyEight_limiting_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.FourSegment.wordStep_cardinality' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FourSegment.stripHistory_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FourSegment.successfulAssignment_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.FourSegment.five_labelled_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FourSegment.sixtyEight_labelled_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.FourSegment.firstHitAssignment_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.FourSegment.five_first_hit_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FourSegment.sixtyEight_first_hit_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.published_parameters_inconsistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.joinedPublishedRate_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.psCandidate_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.psDeform_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.psPhi_uniform_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.psPhi_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.ps_directional_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.ps_not_local_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.psCandidate_not_local_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.joinedPublishedRate_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.joinedPublishedRate_not_local_maximum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.FiniteWitness.orderedSelection_x_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.FiniteWitness.geometricSuccess_eq_word_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.FiniteWitness.finite_selection_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.FiniteWitness.geometric_hit_iff_listed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.FiniteWitness.indexMultiplicity_eq' depends on axioms: [propext, Quot.sound]
'PresuttiStromquist2413.FiniteWitness.geometricHits_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FiniteWitness.finite_axes_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FiniteWitness.permutation512_occurs' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FiniteWitness.finite_selection_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FiniteWitness.ordinary_permutation_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.FiniteWitness.run_projections' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FiniteWitness.run_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FiniteWitness.finite_run_sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FiniteWitness.finite_lift_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FiniteWitness.finite_lift_series' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.FourSegment.physical_sample_ranking' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.RunTemplate.score_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.RunTemplate.num_template' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.RunTemplate.template_limiting_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.RunTemplate.ordinary_packing_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.RunTemplate.arbitrarily_large_permutations_beat_joined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.RunTemplate.arbitrarily_large_permutations_beat_conjecture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PresuttiStromquist2413.ordinaryDensity_le_maximalDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.packing_limit_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.disproves_packing_density_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.joined_rate_is_not_packing_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.exact_witness_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.disproves_numerical_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresuttiStromquist2413.finite_lift_beats_joined' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
