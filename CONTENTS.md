# Contents & Attribution Index

Complete index of all **33 Lean 4 modules** (`45,051` lines of Lean `v4.37.0-rc1` + Mathlib) and **33 standalone Python verifiers** in this repository, organized strictly by the December 1, 2026 adversarial priority and fidelity audit ([`audits/RED_TEAM_PART1.md`](audits/RED_TEAM_PART1.md), [`audits/RED_TEAM_PART2.md`](audits/RED_TEAM_PART2.md), and per-entry priority logs).

---

## 1. Priority-Cleared Original Results (18 Conjectures across 17 Modules)

### Tier 1 (10 Full Formalizations of Exact Published Statements)

1. **`chauhan-shukla-vinayak-conj-4-3`** ([README](results/chauhan-shukla-vinayak-conj-4-3/README.md) · [PROOF](results/chauhan-shukla-vinayak-conj-4-3/PROOF.md) · [verify.py](results/chauhan-shukla-vinayak-conj-4-3/verify.py) · [ChauhanCutComplex43.lean](lean/SolvedConjectures/ChauhanCutComplex43.lean))
   - **Status:** `PROVED · TIER-1 · LEAN 4`
   - **Source:** Chauhan, Shukla & Vinayak, *J. Homotopy Relat. Struct.* (2025), [arXiv:2406.01979v2](https://arxiv.org/html/2406.01979v2#S4), Conjecture 4.3.
   - **Main theorem:** `SquaredCycleCut.conjecture_4_3` (81 audited declarations, standard axioms only).
2. **`fraenkel-six-set-covering`** ([README](results/fraenkel-six-set-covering/README.md) · [PROOF](results/fraenkel-six-set-covering/PROOF.md) · [verify.py](results/fraenkel-six-set-covering/verify.py) · [FraenkelSixSet.lean](lean/SolvedConjectures/FraenkelSixSet.lean))
   - **Status:** `PROVED · TIER-1 · LEAN 4`
   - **Source:** *Acta Arith.* 118 (2005), [Conjecture 1.4](https://doi.org/10.4064/aa118-3-4) (six-set case at arbitrary constant multiplicity).
   - **Main theorems:** `FraenkelSixSet.General.covering_fraenkel_six_integer`, `disjoint_fraenkel_six_integer` (24 audited declarations).
3. **`qu-zang-2026-conj-1-7`** ([README](results/qu-zang-2026-conj-1-7/README.md) · [PROOF](results/qu-zang-2026-conj-1-7/PROOF.md) · [verify.py](results/qu-zang-2026-conj-1-7/verify.py) · [QuZang2026.lean](lean/SolvedConjectures/QuZang2026.lean))
   - **Status:** `DISPROVED · TIER-1 · LEAN 4`
   - **Source:** Qu & Zang, *J. Number Theory* (2026), [arXiv:2501.13753v1](https://arxiv.org/html/2501.13753v1#S1), Conjecture 1.7.
   - **Main theorems:** `QuZang2026.smallest_counterexample`, `minimality`, `diagonal_counts`, `infinite_counterexamples`, `conjecture_1_7_false` (20 audited declarations).
4. **`loho-schymura-tropical-ehrhart-5-14`** ([README](results/loho-schymura-tropical-ehrhart-5-14/README.md) · [PROOF](results/loho-schymura-tropical-ehrhart-5-14/PROOF.md) · [verify.py](results/loho-schymura-tropical-ehrhart-5-14/verify.py) · [LohoSchymura514.lean](lean/SolvedConjectures/LohoSchymura514.lean))
   - **Status:** `DISPROVED · TIER-1 · LEAN 4`
   - **Source:** Loho & Schymura, *Res. Number Theory* (2020), [PMC7510937](https://pmc.ncbi.nlm.nih.gov/articles/PMC7510937/), Conjecture 5.14.
   - **Main theorems:** `LohoSchymura514.coefficient_growth`, `conjecture_514_false` (10 audited declarations).
5. **`sun-scalar-log-convexity`** ([README](results/sun-scalar-log-convexity/README.md) · [PROOF](results/sun-scalar-log-convexity/PROOF.md) · [verify.py](results/sun-scalar-log-convexity/verify.py) · [SunLogConvexity.lean](lean/SolvedConjectures/SunLogConvexity.lean))
   - **Status:** `PROVED · TIER-1 · LEAN 4`
   - **Source:** Zhi-Wei Sun, [MathOverflow #479301, July 25, 2026 scalar follow-up](https://mathoverflow.net/questions/479301/#comment1340597_513542).
   - **Main theorems:** `SunLogConvexity.scalar_strict_log_convex`, `weighted_strict_log_convex` (2 audited declarations).
6. **`gupta-2026-poset-q14`** ([README](results/gupta-2026-poset-q14/README.md) · [PROOF](results/gupta-2026-poset-q14/PROOF.md) · [verify.py](results/gupta-2026-poset-q14/verify.py) · [GuptaPosetQ14.lean](lean/SolvedConjectures/GuptaPosetQ14.lean))
   - **Status:** `DISPROVED · TIER-1 · LEAN 4`
   - **Source:** Gupta, [arXiv:2607.23926v2](https://arxiv.org/html/2607.23926v2#S8), Question 14.
   - **Main theorems:** `GuptaPosetQ14.extensionWordEquiv`, `card_linear_extensions`, `linear_extension_spectra`, `question14_counterexample_linear_extensions` (21 audited declarations; closes the Red-Team Part 2 linear-extension bijection directly on `Equiv.Perm (Fin 34)`).
7. **`davila-cograph-zombie-and-burning`** (Davila Conjecture 20; also contains Path Burning Q22 below) ([README](results/davila-cograph-zombie-and-burning/README.md) · [PROOF](results/davila-cograph-zombie-and-burning/PROOF.md) · [verify.py](results/davila-cograph-zombie-and-burning/verify.py) · [DavilaCographZombie.lean](lean/SolvedConjectures/DavilaCographZombie.lean))
   - **Status:** `PROVED (Conj. 20) · TIER-1 · LEAN 4`
   - **Source:** Davila, [arXiv:2607.16382v1](https://arxiv.org/html/2607.16382v1#S7), Conjecture 20.
   - **Main theorems:** `DavilaCographZombie.seinsche`, `p4Free_iff_isCograph`, `davila_conjecture_20_p4Free`, `zombieDamage_eq_two_smallest` (23 total audited declarations in module; closes the Red-Team Part 2 cograph-cotree equivalence directly for every finite `SimpleGraph`).
8. **`tropical-matroid-conjecture-2026`** ([README](results/tropical-matroid-conjecture-2026/README.md) · [PROOF](results/tropical-matroid-conjecture-2026/PROOF.md) · [verify.py](results/tropical-matroid-conjecture-2026/verify.py) · [TropicalMatroidConjecture2026.lean](lean/SolvedConjectures/TropicalMatroidConjecture2026.lean))
   - **Status:** `DISPROVED · TIER-1 · LEAN 4`
   - **Source:** Masato Konoike, *On the magic positivity of Ehrhart polynomials of dilated polytopes*, [arXiv:2504.21395v1](https://arxiv.org/html/2504.21395v1#S5.Thmthm9), Question 5.9.
   - **Main theorems:** `HypersimplexMagic.lattice_count_three_ten`, `magic_at_three`, `index_three_ten`, `question_5_9_false` (4 audited declarations; exact magic index `3` vs. predicted `4` for `Delta_{3,10}`).
9. **`topology-conjecture-2026`** ([README](results/topology-conjecture-2026/README.md) · [PROOF](results/topology-conjecture-2026/PROOF.md) · [verify.py](results/topology-conjecture-2026/verify.py) · [TopologyConjecture2026.lean](lean/SolvedConjectures/TopologyConjecture2026.lean))
   - **Status:** `PROVED · TIER-1 · LEAN 4`
   - **Source:** *On the Vertex Decomposability of r-Independence Complexes of Trees*, [arXiv:2605.25150v1](https://arxiv.org/html/2605.25150v1#S3.Thmtheorem7), Question 3.7.
   - **Main theorems:** `TopologyConjecture2026.graph_shedding_iff`, `question_3_7`, `shedding_restrict_ball`, `path_four_sharpness` (11 audited declarations; radius-`3r` local characterization for all finite trees and simple graphs + `P_4` sharpness + `O(nr^3)` tree recurrence).
10. **`number-theory-conjecture-2026`** ([README](results/number-theory-conjecture-2026/README.md) · [PROOF](results/number-theory-conjecture-2026/PROOF.md) · [verify.py](results/number-theory-conjecture-2026/verify.py) · [NumberTheoryConjecture2026.lean](lean/SolvedConjectures/NumberTheoryConjecture2026.lean))
    - **Status:** `PROVED · TIER-1 · LEAN 4`
    - **Source:** *Fixed Hooks in Arbitrary Columns of Partitions*, *INTEGERS* 25 (2025), A28, [§5, Conjecture 1, p. 13](https://math.colgate.edu/~integers/z28/z28.pdf#page=13) ([arXiv:2406.08609](https://arxiv.org/abs/2406.08609)).
    - **Main theorems:** `ColumnHooks.conjecture_one`, `coefficient_support`, `shifted_support` (3 audited declarations; exact support `n >= m - 1` for all `k >= m >= 2` and sharper shifted threshold `2m + k - 3`).

### Tier 2 (8 Conjectures across 7 Additional Modules + Path Burning Q22, with Stated Scope, Published Bridge, or Hybrid Analytic Tail)

11. **`griffin-ono-jensen-n6-n12`** ([README](results/griffin-ono-jensen-n6-n12/README.md) · [PROOF](results/griffin-ono-jensen-n6-n12/PROOF.md) · [verify.py](results/griffin-ono-jensen-n6-n12/verify.py) · [GriffinOnoJensen.lean](lean/SolvedConjectures/GriffinOnoJensen.lean))
    - **Status:** `PROVED · TIER-2 (HYBRID LEAN + ANALYTIC TAIL) · LEAN 4` ([arXiv:1902.07321v2](https://arxiv.org/pdf/1902.07321v2#page=3), p. 3 table `N(6..12) = 610, 908, 1269, 1701, 2210, 2787, 3455`; 50 audited declarations: Euler pentagonal identity, all 7 last failures, all `155,060` finite shifts through `n = 23,999`, `grouped_tail_antitone`, and `seven_thresholds_iff_degree12_tail`; strict-order Python verifier closes the Red-Team Part 1 ordering check and certifies the `n >= 24,000` Lehmer-Rademacher tail).
12. **`wang-wang-spider-conj-3-5`** ([README](results/wang-wang-spider-conj-3-5/README.md) · [PROOF](results/wang-wang-spider-conj-3-5/PROOF.md) · [verify.py](results/wang-wang-spider-conj-3-5/verify.py) · [WangWangSpider35.lean](lean/SolvedConjectures/WangWangSpider35.lean))
    - **Status:** `DISPROVED · TIER-2 · LEAN 4` (verified against [arXiv:2112.06619v1](https://arxiv.org/pdf/2112.06619v1#page=8), Conj. 3.5; 14 audited declarations).
13. **`zhu-2026-equivariant-log-concavity`** ([README](results/zhu-2026-equivariant-log-concavity/README.md) · [PROOF](results/zhu-2026-equivariant-log-concavity/PROOF.md) · [verify.py](results/zhu-2026-equivariant-log-concavity/verify.py) · [ZhuEquivariant43.lean](lean/SolvedConjectures/ZhuEquivariant43.lean))
    - **Status:** `DISPROVED · TIER-2 · LEAN 4` ([arXiv:2602.12623v1](https://arxiv.org/html/2602.12623v1#S4), Conj. 4.3 via Prop. 3.29; 35 audited declarations).
14. **`beaudou-mycielski-conjecture`** ([README](results/beaudou-mycielski-conjecture/README.md) · [PROOF](results/beaudou-mycielski-conjecture/PROOF.md) · [verify.py](results/beaudou-mycielski-conjecture/verify.py) · [BeaudouMycielski.lean](lean/SolvedConjectures/BeaudouMycielski.lean))
    - **Status:** `PROVED · TIER-2 · LEAN 4` ([arXiv:1610.03999](https://arxiv.org/html/1610.03999#S8), all `k >= 1` via Theorem 9 partial 2-tree characterization; 5 audited declarations).
15. **`davila-cograph-zombie-and-burning` (Path Burning Q22)** ([README](results/davila-cograph-zombie-and-burning/README.md) · [PROOF](results/davila-cograph-zombie-and-burning/PROOF.md) · [verify.py](results/davila-cograph-zombie-and-burning/verify.py) · [DavilaCographZombie.lean](lean/SolvedConjectures/DavilaCographZombie.lean))
    - **Status:** `DISPROVED · TIER-2 · LEAN 4` ([arXiv:2409.11328v2](https://arxiv.org/html/2409.11328v2#S5), *Discrete Math.* 2026, Q22; `P_12` takes `4` rounds vs. `5`, infinite even family `P_{t(t+1)/2 + 2}` takes `t` vs. `t + 1`).
16. **`suho-oh-2026-matroid-q7`** ([README](results/suho-oh-2026-matroid-q7/README.md) · [PROOF](results/suho-oh-2026-matroid-q7/PROOF.md) · [verify.py](results/suho-oh-2026-matroid-q7/verify.py) · [SuHoOh2026.lean](lean/SolvedConjectures/SuHoOh2026.lean))
    - **Status:** `DISPROVED · TIER-2 · LEAN 4` ([arXiv:2609.17446v2](https://arxiv.org/html/2609.17446v2#S7), Q7.2 for `U_{3,6}` and all `U_{d,d+2}`, `d >= 4`, plus written proof for Q7.3; 18 audited declarations).
17. **`zerovnik-mobius-domination`** ([README](results/zerovnik-mobius-domination/README.md) · [PROOF](results/zerovnik-mobius-domination/PROOF.md) · [verify.py](results/zerovnik-mobius-domination/verify.py) · [ZerovnikMobius.lean](lean/SolvedConjectures/ZerovnikMobius.lean))
    - **Status:** `DISPROVED · TIER-2 · LEAN 4` ([*Comput. Appl. Math.* 2025](https://doi.org/10.1007/s40314-025-03201-2), all four 2-domination minima equal `7 < 8` + odd lifts; 10 audited declarations).
18. **`cervantes-harris-broadcast-domination`** ([README](results/cervantes-harris-broadcast-domination/README.md) · [PROOF](results/cervantes-harris-broadcast-domination/PROOF.md) · [verify.py](results/cervantes-harris-broadcast-domination/verify.py) · [CervantesHarrisBroadcast.lean](lean/SolvedConjectures/CervantesHarrisBroadcast.lean))
    - **Status:** `PROVED · TIER-2 · LEAN 4` ([*Res. Number Theory* 2026](https://doi.org/10.1007/s40687-026-00623-0), Conjs. 4.10 & 6.2; 13 audited declarations).

---

## 2. Strengthened Bounds, Uniqueness Extensions & Caveated Contributions (10 Modules)

Each entry below carries explicit scope notes or credits prior partial/full public resolutions surfaced by our December 1, 2026 audit:

19. **`presutti-stromquist-2413`** ([README](results/presutti-stromquist-2413/README.md) · [PresuttiStromquist2413.lean](lean/SolvedConjectures/PresuttiStromquist2413.lean))
    - **Distinct contribution:** Stronger Lean-verified lower bounds (`0.1047373118...` ordinary permutation lift; `0.1047399550070...` 68-vertex profile) and formal proof of printed parameter inconsistency (87 audited declarations).
    - **Prior art credited:** First disproof of both clauses of Conjecture 10.1 in [aliromman/math#84](https://github.com/aliromman/math/pull/84) (Nov 26, 2026; `0.1047363701...`).
20. **`chu-2020-mstd-conj-1-3`** ([README](results/chu-2020-mstd-conj-1-3/README.md) · [Chu2020MSTD.lean](lean/SolvedConjectures/Chu2020MSTD.lean))
    - **Distinct contribution:** Lean-verified classification proving **exactly four** maximum-cardinality MSTD subsets for every `n >= 19` (`Chu2020MSTD.extremizers_classification`).
    - **Prior art credited:** Maximum `n - 7` formula in [zenodo.23204248](https://doi.org/10.5281/zenodo.23204248) (Oct 7, 2026) and [open-math-agents#9035](https://github.com/lefttosolve2/open-math-agents/pull/9035) (Nov 27, 2026).
21. **`braun-solus-2024-conj-1`** ([README](results/braun-solus-2024-conj-1/README.md) · [BraunSolus2024.lean](lean/SolvedConjectures/BraunSolus2024.lean))
    - **Distinct contribution:** Three inequivalent 4D simplices on a distinct divisibility poset plus Lean-verified counterexamples in **every** dimension `d >= 4` (40 audited declarations).
    - **Prior art credited:** First 4D counterexample pair in [trureturing#7333](https://github.com/the-omega-institute/trureturing/issues/7333#issuecomment-5733245266) (Sept 18, 2026).
22. **`obryant-nathanson-2025-greedy-bh`** ([README](results/obryant-nathanson-2025-greedy-bh/README.md) · [OBryantNathansonBh.lean](lean/SolvedConjectures/OBryantNathansonBh.lean))
    - **Distinct contribution:** Lean 4 kernel-verified proof of eventual degree-`(k - 1)` quasipolynomiality for every fixed `k >= 1` (38 audited declarations).
    - **Prior art credited:** Written all-index proof posted Nov 30, 2026 (20:35 UTC) at [FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/fcc40a9acaf1bc098c258edaca5a699d321d5379/problems/greedy-bh-quasipolynomial/im-results/eventual-quasipolynomial-agent25.md).
23. **`aldous-open-problems`** ([README](results/aldous-open-problems/README.md) · [AldousOpenProblems.lean](lean/SolvedConjectures/AldousOpenProblems.lean))
    - **Distinct contribution:** Smaller 11-vertex adjacent-move cat-and-mouse witness and Lean 4 formalization of both starting laws and Metropolis comparisons (65 audited declarations).
    - **Prior art credited:** Continuous-time cat-and-mouse answered in [arXiv:1210.5236](https://arxiv.org/abs/1210.5236); complete-graph Metropolis formula in [zenodo.23264844](https://doi.org/10.5281/zenodo.23264844) (Oct 9, 2026).
24. **`deaett-hall-ag23-psd-rank`** ([README](results/deaett-hall-ag23-psd-rank/README.md) · [DeaettHallAG23.lean](lean/SolvedConjectures/DeaettHallAG23.lean))
    - **Caveat:** Explicit rational `15 x 21` Euclidean Gram factor and Lean proof of `mr_+ = 15` over `R` and `C` (26 declarations); classical complex Hesse SIC vectors imply the complex upper bound.
25. **`wellman-2018-plabic-conj-6-6`** ([README](results/wellman-2018-plabic-conj-6-6/README.md) · [WellmanPlabic66.lean](lean/SolvedConjectures/WellmanPlabic66.lean))
    - **Caveat:** Refutes only the exclusivity clause of Wellman's 2018 formulation using two previously tabulated vertices; later opposite-vertex Conjecture 2.10 survives.
26. **`tamimi-sandpile-conj-5-2-18`** ([README](results/tamimi-sandpile-conj-5-2-18/README.md) · [TamimiSandpile5218.lean](lean/SolvedConjectures/TamimiSandpile5218.lean))
    - **Caveat:** Certifies literal failure at `n = 2, 3` and proves the corrected prime-family theorem for `n >= 4`; invariant-factor structure follows earlier join theorems.
27. **`lewis-hurwitz-f4`** (Duro Q4.17) ([README](results/lewis-hurwitz-f4/README.md) · [LewisHurwitzF4.lean](lean/SolvedConjectures/LewisHurwitzF4.lean))
    - **Caveat:** Formalizes the infinite Pell witness sequence (`82, 2705, 91810, ...`); passage to symmetric-group character zeros (`D(n) = 1`) is in `PROOF.md`. Note: directory name reflects an initial lab label; the theorem addresses Duro Q4.17.
28. **`petrov-scott-s3-clone`** ([README](results/petrov-scott-s3-clone/README.md) · [PetrovScottS3.lean](lean/SolvedConjectures/PetrovScottS3.lean))
    - **Caveat:** Proves `-1` coefficient for the column-ordered minor and nonremovable poles for the four standard quasideterminants; the paper leaves the minor convention unspecified.

---

## 3. Independent Lean 4 Formalizations With Earlier Public Proofs (6 Modules)

These modules are retained solely as independently constructed, zero-`sorry` Lean 4 formalizations and are **excluded** from original-discovery counts:

29. **`kang-lee-lim-2026-disk-cluster`** ([KangLeeLim2026.lean](lean/SolvedConjectures/KangLeeLim2026.lean)) - Prior preprint [zenodo.24705936](https://doi.org/10.5281/zenodo.24705936) (Dec 1, 2026 04:13 UTC) & [FlareZ123/sniper#754](https://github.com/FlareZ123/sniper/pull/754).
30. **`bayer-cut-complex-5-9`** ([BayerCutComplex59.lean](lean/SolvedConjectures/BayerCutComplex59.lean)) - Follows in one step from Proposition 5.3 + hereditary Proposition 4.6 of the source papers.
31. **`runbo-li-2026-practical-numbers`** ([RunboLi2026Practical.lean](lean/SolvedConjectures/RunboLi2026Practical.lean)) - Prior disproof for multiples of 30 in [zenodo.24585372](https://doi.org/10.5281/zenodo.24585372) (Nov 27, 2026); `positive_prime_power_families` proves the `3^h` and `5^h` towers.
32. **`butler-lucky-parking-conj-13`** ([ButlerParking13.lean](lean/SolvedConjectures/ButlerParking13.lean)) - Prior proof on [MathDB](https://mathdb.com/p/366204/the-polynomial-form-conjecture-for-lucky-spots-in-parking-fu) and Lean PR [aliromman/math#80](https://github.com/aliromman/math/pull/80) (merged Nov 27, 2026).
33. **`heim-neuhauser-2025-k-regular`** ([HeimNeuhauserThreshold.lean](lean/SolvedConjectures/HeimNeuhauserThreshold.lean)) - Prior full threshold proofs in [zenodo.24267875](https://doi.org/10.5281/zenodo.24267875) (Nov 16) and [zenodo.24596158](https://doi.org/10.5281/zenodo.24596158) (Nov 27, 2026).
34. **`reid-l-tromino-parity`** ([ReidLTromino.lean](lean/SolvedConjectures/ReidLTromino.lean)) - Prior width-10/12 paper & Lean deposit in [zenodo.24626642](https://doi.org/10.5281/zenodo.24626642) & [zenodo.24626229](https://doi.org/10.5281/zenodo.24626229) (Nov 28, 2026), and full Conjecture B deposit in [zenodo.24641680](https://doi.org/10.5281/zenodo.24641680) (Nov 29, 2026).
