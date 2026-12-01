# solved-conjectures

Lean 4 (`v4.37.0-rc1` + Mathlib) formalizations and standalone exact-arithmetic Python verifiers for open conjectures and questions across combinatorics, number theory, graph theory, discrete geometry, and probability.

Every module in [`lean/SolvedConjectures/`](lean/SolvedConjectures/) compiles with zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide` (`Lean.ofReduceBool`). Across all audited declarations, `#print axioms` reports only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Before publishing, every result underwent an adversarial referee and priority audit ([Part 1](audits/RED_TEAM_PART1.md), [Part 2](audits/RED_TEAM_PART2.md), and per-entry December 1, 2026 search logs) checking arXiv, journals, Zenodo, DataCite, MathOverflow, public proof repositories, and [`1337isnot1337/solved-conjectures`](https://github.com/1337isnot1337/solved-conjectures). Results where earlier public proofs or counterexamples surfaced are explicitly separated below and credited to their prior sources.

**Peer-review notice.** Lean verifies the formal propositions stated in each module, and each `verify.py` independently checks the finite certificates. None of these write-ups have undergone external journal peer review.

---

## Summary of Priority-Cleared Results (18 Conjectures across 17 Lean 4 Modules)

No earlier public resolution was located for these 18 conjectures and open questions as of December 1, 2026.

### Tier 1: Complete Lean 4 Proofs and Disproofs of Exact Published Statements (10 Conjectures)

| # | Problem & Source | Verdict | Key Result | Lean Module | Entry |
|---:|---|---|---|---|---|
| 1 | Chauhan, Shukla & Vinayak (*J. Homotopy Relat. Struct.* 2025, [arXiv:2406.01979v2](https://arxiv.org/html/2406.01979v2#S4)), **Conjecture 4.3** | `PROVED` | For all `k >= 4` and `n >= 2k + 3`, the `k`-cut complex of `C_n^2` is homotopy equivalent to a wedge of `C(n-1, k-1) - n(2^(k-1) - 1)` spheres of dimension `n - k - 1`. | [`ChauhanCutComplex43.lean`](lean/SolvedConjectures/ChauhanCutComplex43.lean) | [`results/chauhan-shukla-vinayak-conj-4-3/`](results/chauhan-shukla-vinayak-conj-4-3/) |
| 2 | Six-Set Covering Fraenkel Conjecture ([*Acta Arith.* 118 (2005)](https://doi.org/10.4064/aa118-3-4), **Conjecture 1.4**, `m = 6`) | `PROVED` | Complete necessity and sufficiency classification for 6 rational floor sets covering `Z` at arbitrary constant multiplicity (forces `q = 63`, numerators `delta * 2^j`, relative shifts `(0, 16, 24, 28, 30, 31)`), extending the 2000 disjoint-partition case. | [`FraenkelSixSet.lean`](lean/SolvedConjectures/FraenkelSixSet.lean) | [`results/fraenkel-six-set-covering/`](results/fraenkel-six-set-covering/) |
| 3 | Qu & Zang (*J. Number Theory* 2026, [arXiv:2501.13753v1](https://arxiv.org/html/2501.13753v1#S1)), **Conjecture 1.7** | `DISPROVED` | Odd-part hook bias reverses first at `(n, k) = (13, 10)` (`5 < 6`, minimality proved for all `n < 13`) and fails along the infinite diagonal `o_k(k + 3) = 5 < k/2 + 1 = o_{k+1}(k + 3)` for every even `k >= 10`. | [`QuZang2026.lean`](lean/SolvedConjectures/QuZang2026.lean) | [`results/qu-zang-2026-conj-1-7/`](results/qu-zang-2026-conj-1-7/) |
| 4 | Loho & Schymura (*Res. Number Theory* 2020, [PMC7510937](https://pmc.ncbi.nlm.nih.gov/articles/PMC7510937/)), **Tropical Ehrhart Conjecture 5.14** | `DISPROVED` | Explicit `3 x 4` integer matrix whose linear tropical Ehrhart coefficient satisfies `6 c_1(b) = -b^3 + 7b^2 - 6`, giving logarithmic growth `3 > 2 = tm_1(M)`. | [`LohoSchymura514.lean`](lean/SolvedConjectures/LohoSchymura514.lean) | [`results/loho-schymura-tropical-ehrhart-5-14/`](results/loho-schymura-tropical-ehrhart-5-14/) |
| 5 | Zhi-Wei Sun ([MathOverflow #479301, July 25, 2026 follow-up](https://mathoverflow.net/questions/479301/#comment1340597_513542)), **Scalar Log-Convexity** | `PROVED` | Strict log-convexity of `S_n^(m)(1) = sum_{k=0}^n C(n+k, k)^m` for every real `m >= 2` (settling `m >= 5`), plus weighted extension for all `q >= 2^(2 - m)`. | [`SunLogConvexity.lean`](lean/SolvedConjectures/SunLogConvexity.lean) | [`results/sun-scalar-log-convexity/`](results/sun-scalar-log-convexity/) |
| 6 | Gupta ([arXiv:2607.23926v2](https://arxiv.org/html/2607.23926v2#S8)), **Question 14** | `DISPROVED` | 34-element poset with `4,225,719` ordinary `Equiv.Perm (Fin 34)` linear extensions separates full majority cycle spectrum `{3, 4}` from incomparable-pair spectrum `{3}` (bijection `extensionWordEquiv` proved in Lean 4), plus unbounded missing intervals. | [`GuptaPosetQ14.lean`](lean/SolvedConjectures/GuptaPosetQ14.lean) | [`results/gupta-2026-poset-q14/`](results/gupta-2026-poset-q14/) |
| 7 | Davila ([arXiv:2607.16382v1](https://arxiv.org/html/2607.16382v1#S7)), **Cograph Zombie-Damage Conjecture 20** | `PROVED` | Exact two-co-component formula `zdmg(G) = q(H_(1)) + q(H_(2))` proved directly for every finite connected induced-`P_4`-free `SimpleGraph` without a universal vertex via Seinsche's theorem (`p4Free_iff_isCograph`). | [`DavilaCographZombie.lean`](lean/SolvedConjectures/DavilaCographZombie.lean) | [`results/davila-cograph-zombie-and-burning/`](results/davila-cograph-zombie-and-burning/) |
| 8 | Masato Konoike ([arXiv:2504.21395v1](https://arxiv.org/html/2504.21395v1#S5.Thmthm9)), **Hypersimplex Magic-Index Question 5.9** | `DISPROVED` | For `n = 10, k = 2`, the hypersimplex `Delta_{3,10}` has exact magic index `3` rather than the predicted `4`, proved directly from lattice-point counts via formal power series. | [`TropicalMatroidConjecture2026.lean`](lean/SolvedConjectures/TropicalMatroidConjecture2026.lean) | [`results/tropical-matroid-conjecture-2026/`](results/tropical-matroid-conjecture-2026/) |
| 9 | Higher Independence Complexes of Trees ([arXiv:2605.25150v1](https://arxiv.org/html/2605.25150v1#S3.Thmtheorem7)), **Question 3.7** | `PROVED` | Complete local forbidden-set characterization of shedding vertices in `lk_{Ind_r(G)}(A)` within the marked radius-`3r` ball for every finite tree and simple graph, plus `P_4` sharpness showing radius `2` fails at `r = 1` and an `O(nr^3)` tree recurrence. | [`TopologyConjecture2026.lean`](lean/SolvedConjectures/TopologyConjecture2026.lean) | [`results/topology-conjecture-2026/`](results/topology-conjecture-2026/) |
| 10 | Fixed Hooks in Arbitrary Columns (*INTEGERS* 25 (2025), A28, [§5, Conjecture 1](https://math.colgate.edu/~integers/z28/z28.pdf#page=13), [arXiv:2406.08609](https://arxiv.org/abs/2406.08609)), **Conjecture 1** | `PROVED` | For every `k >= m >= 2`, the published generating-function difference has zero coefficients for `n < m - 1` and strictly positive coefficients for all `n >= m - 1`, plus exact shifted threshold `2m + k - 3`. | [`NumberTheoryConjecture2026.lean`](lean/SolvedConjectures/NumberTheoryConjecture2026.lean) | [`results/number-theory-conjecture-2026/`](results/number-theory-conjecture-2026/) |

### Tier 2: Lean 4 Proofs and Disproofs (with Stated Scope, Published Bridge, or Hybrid Analytic Tail) (8 Conjectures)

| # | Problem & Source | Verdict | Key Result & Scope Note | Lean Module | Entry |
|---:|---|---|---|---|---|
| 11 | Griffin, Ono, Rolen & Zagier ([arXiv:1902.07321v2](https://arxiv.org/pdf/1902.07321v2#page=3), p. 3 table), **Partition Jensen Thresholds `N(6..12)`** | `PROVED` | Certifies `N(6..12) = 610, 908, 1269, 1701, 2210, 2787, 3455`. Lean verifies Euler's pentagonal identity, all 7 last failures, all `155,060` finite pairs through `n = 23,999`, and equivalence to the `n >= 24,000` degree-12 Lehmer-Rademacher tail certified by `verify.py` and `PROOF.md`. | [`GriffinOnoJensen.lean`](lean/SolvedConjectures/GriffinOnoJensen.lean) | [`results/griffin-ono-jensen-n6-n12/`](results/griffin-ono-jensen-n6-n12/) |
| 12 | Wang & Wang ([arXiv:2112.06619v1](https://arxiv.org/pdf/2112.06619v1#page=8)), **Conjecture 3.5** | `DISPROVED` | Spider `S(600, 24, 1)` has `e_6 e_5^124` coefficient `-2499 * 4^122 < 0`; infinite counterexample family `b = 30t + 24`, `a = b^2 + b`. Verified against v1 statement. | [`WangWangSpider35.lean`](lean/SolvedConjectures/WangWangSpider35.lean) | [`results/wang-wang-spider-conj-3-5/`](results/wang-wang-spider-conj-3-5/) |
| 13 | Zhu ([arXiv:2602.12623v1](https://arxiv.org/html/2602.12623v1#S4)), **Conjecture 4.3** | `DISPROVED` | Equivariant log-concavity fails at `(n, m, d) = (20, 6, 15)` (sign multiplicities `4` vs. `1`) and for `n = k^2 - 1` for all odd `k >= 5` (identifies graded pieces via published Prop. 3.29). | [`ZhuEquivariant43.lean`](lean/SolvedConjectures/ZhuEquivariant43.lean) | [`results/zhu-2026-equivariant-log-concavity/`](results/zhu-2026-equivariant-log-concavity/) |
| 14 | Beaudou, Foucaud & Naserasr (*JCTB* 2017, [arXiv:1610.03999](https://arxiv.org/html/1610.03999#S8)), **Mycielski Homomorphism Conjecture** | `PROVED` | For every `k >= 1`, every finite partial 2-tree (`K_4`-minor-free via Thm. 9) of odd girth `>= 2k + 1` maps homomorphically to `M_k(C_{2k+1})`. | [`BeaudouMycielski.lean`](lean/SolvedConjectures/BeaudouMycielski.lean) | [`results/beaudou-mycielski-conjecture/`](results/beaudou-mycielski-conjecture/) |
| 15 | Two-Player Burning Game ([arXiv:2409.11328v2](https://arxiv.org/html/2409.11328v2#S5), *Discrete Math.* 2026), **Question 22** | `DISPROVED` | `P_12` takes `4` rounds vs. predicted `5`; for every even `t >= 4`, `P_{t(t+1)/2 + 2}` takes `t` rounds vs. `t + 1`. | [`DavilaCographZombie.lean`](lean/SolvedConjectures/DavilaCographZombie.lean) | [`results/davila-cograph-zombie-and-burning/`](results/davila-cograph-zombie-and-burning/) |
| 16 | SuHo Oh ([arXiv:2609.17446v2](https://arxiv.org/html/2609.17446v2#S7)), **Question 7.2** | `DISPROVED` | `U_{3,6}` produces non-matroidal truncated h-vector `(1, 3, 6, 4)`; `U_{d, d+2}` violates log-concavity for all `d >= 4` (uses known h-vector obstructions; written proof for Q7.3). | [`SuHoOh2026.lean`](lean/SolvedConjectures/SuHoOh2026.lean) | [`results/suho-oh-2026-matroid-q7/`](results/suho-oh-2026-matroid-q7/) |
| 17 | Reflected-Grid Domination ([*Comput. Appl. Math.* 2025](https://doi.org/10.1007/s40314-025-03201-2)), **Strictness Conjecture** | `DISPROVED` | 16-vertex reflected `4 x 4` Mobius grid achieves `7 < 8` across all four published 2-domination parameters, with odd-circumference lifts `7k < 8k`. | [`ZerovnikMobius.lean`](lean/SolvedConjectures/ZerovnikMobius.lean) | [`results/zerovnik-mobius-domination/`](results/zerovnik-mobius-domination/) |
| 18 | Cervantes & Harris ([*Res. Number Theory* 2026](https://doi.org/10.1007/s40687-026-00623-0)), **Conjectures 4.10 & 6.2** | `PROVED` | Strictly sharper periodic broadcast densities `1/10, 1/8, 1/7` for `(4, 2), (4, 3), (4, 4)` (beating `9/80, 1/7, 1/6`) plus all-strength aperiodic demand-one lower bound. | [`CervantesHarrisBroadcast.lean`](lean/SolvedConjectures/CervantesHarrisBroadcast.lean) | [`results/cervantes-harris-broadcast-domination/`](results/cervantes-harris-broadcast-domination/) |

---

## Strengthened Records, Extensions & Attributed Formalizations (16 Additional Modules)

See [`CONTENTS.md`](CONTENTS.md) and the full referee audits ([`audits/RED_TEAM_PART1.md`](audits/RED_TEAM_PART1.md), [`audits/RED_TEAM_PART2.md`](audits/RED_TEAM_PART2.md)) for complete attribution of earlier public preprints and PRs. Highlights of what remains distinct in these modules:

- **Stronger `2413` packing lower bound ([`PresuttiStromquist2413.lean`](lean/SolvedConjectures/PresuttiStromquist2413.lean)):** Prior disproof credited to [aliromman/math#84](https://github.com/aliromman/math/pull/84) (Nov 26, 2026; `0.1047363701...`). This module proves strictly higher lower bounds: `299841229 / 2862792864 > 0.1047373118` (ordinary permutation lift) and `418882973197027777897099 / 3999266308342047333395184 > 0.1047399550070677` (68-vertex profile), plus a Lean proof of an internal inconsistency in the chapter's printed parameter windows.
- **Exact 4-extremizer classification for largest MSTD subsets ([`Chu2020MSTD.lean`](lean/SolvedConjectures/Chu2020MSTD.lean)):** Prior proofs of `max |A| = n - 7` credited to [zenodo.23204248](https://doi.org/10.5281/zenodo.23204248) (Oct 7, 2026) and [open-math-agents#9035](https://github.com/lefttosolve2/open-math-agents/pull/9035) (Nov 27, 2026). `Chu2020MSTD.extremizers_classification` proves that **exactly four** subsets attain `n - 7` for every `n >= 19`.
- **All-dimension `d >= 4` reflexive IDP simplex counterexamples ([`BraunSolus2024.lean`](lean/SolvedConjectures/BraunSolus2024.lean)):** Prior 4D witness pair credited to [trureturing#7333](https://github.com/the-omega-institute/trureturing/issues/7333#issuecomment-5733245266) (Sept 18, 2026). This module proves three inequivalent 4D simplices on a distinct poset and lifts counterexamples to every dimension `d >= 4`.
- **First Lean 4 formalization of greedy `B_h` quasipolynomiality ([`OBryantNathansonBh.lean`](lean/SolvedConjectures/OBryantNathansonBh.lean)):** Prior written proof credited to [FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/fcc40a9acaf1bc098c258edaca5a699d321d5379/problems/greedy-bh-quasipolynomial/im-results/eventual-quasipolynomial-agent25.md) (Nov 30, 2026). Proves exact degree `k - 1` on every eventual residue class for every fixed `k >= 1` in Lean 4.
- **Explicit rational `15 x 21` Gram factor for `AG(2, 3)` ([`DeaettHallAG23.lean`](lean/SolvedConjectures/DeaettHallAG23.lean)):** Certifies minimum PSD rank `15` over both `R` and `C` (noting classical complex Hesse SIC vectors imply the complex bound) and supplies an explicit rational Euclidean factor.
- **Smaller 11-vertex cat-and-mouse witness ([`AldousOpenProblems.lean`](lean/SolvedConjectures/AldousOpenProblems.lean)):** Prior continuous-time disproof credited to [arXiv:1210.5236](https://arxiv.org/abs/1210.5236) and Metropolis formula to [zenodo.23264844](https://doi.org/10.5281/zenodo.23264844); certifies a smaller 11-vertex adjacent-move witness and both starting-law comparisons in Lean 4.
- **Additional caveated / attributed Lean 4 formalizations:** `WellmanPlabic66.lean`, `TamimiSandpile5218.lean`, `LewisHurwitzF4.lean` (Duro Q4.17), `PetrovScottS3.lean`, `KangLeeLim2026.lean`, `BayerCutComplex59.lean`, `RunboLi2026Practical.lean`, `ButlerParking13.lean`, `HeimNeuhauserThreshold.lean`, and `ReidLTromino.lean` (all prior sources documented in [`CONTENTS.md`](CONTENTS.md)).

---

## Reproducing All Verifications

### 1. Standalone Python Verifiers (33/33, standard library only) + Static Audit

```sh
python3 scripts/verify_all.py
```

### 2. Full Lean 4 Kernel Build (all 33 modules, `45,051` lines, Lean `v4.37.0-rc1`)

```sh
cd lean
lake exe cache get
lake build
```

To check a single module directly against the cached Mathlib environment:

```sh
cd lean
lake env lean SolvedConjectures/QuZang2026.lean
```
