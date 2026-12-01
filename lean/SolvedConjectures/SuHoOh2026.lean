import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Truncated coparking functions

The truncation is defined in arXiv:2609.17446v2, Definitions 4.1 and 4.9 and §4.8.
-/

namespace SuHoOh2026
namespace UniformSix

open Finset

/-- The rank of a finite set as a natural number. -/
noncomputable def finiteRank {α : Type*} (M : Matroid α) (s : Finset α) : ℕ :=
  (M.eRk (s : Set α)).toNat

lemma cast_finiteRank {α : Type*} (M : Matroid α) (s : Finset α) :
    (finiteRank M s : ℕ∞) = M.eRk (s : Set α) := by
  apply ENat.natCast_toNat
  exact ((M.eRk_le_encard _).trans_lt (by simp)).ne

lemma rank_mono {α : Type*} (M : Matroid α) {s t : Finset α} (h : s ⊆ t) :
    finiteRank M s ≤ finiteRank M t := by
  exact_mod_cast (show (finiteRank M s : ℕ∞) ≤ finiteRank M t by
    simpa only [cast_finiteRank] using M.eRk_mono (show (s : Set α) ⊆ t from h))

lemma rank_le_card {α : Type*} (M : Matroid α) (s : Finset α) : finiteRank M s ≤ s.card := by
  exact_mod_cast (show (finiteRank M s : ℕ∞) ≤ s.card by
    simpa only [cast_finiteRank, Set.encard_coe_eq_coe_finsetCard] using M.eRk_le_encard (s : Set α))

lemma indep_iff_rank {α : Type*} (M : Matroid α) (s : Finset α) :
    M.Indep (s : Set α) ↔ finiteRank M s = s.card := by
  rw [Matroid.indep_iff_eRk_eq_encard_of_finite s.finite_toSet,
    ← cast_finiteRank, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Iff.rfl

lemma rank_submod {α : Type*} [DecidableEq α] (M : Matroid α) (s t : Finset α) :
    finiteRank M (s ∩ t) + finiteRank M (s ∪ t) ≤ finiteRank M s + finiteRank M t := by
  exact_mod_cast (show (finiteRank M (s ∩ t) : ℕ∞) + finiteRank M (s ∪ t) ≤
      finiteRank M s + finiteRank M t by
    simpa only [cast_finiteRank, coe_inter, coe_union] using M.eRk_submod (s : Set α) (t : Set α))

/-- Every six-point simple restriction has an independent-triple count different from 14.
The proof uses submodularity to merge rank-two sets sharing a pair. -/
theorem six_point_exclusion {α : Type*} (M : Matroid α) (s : Finset α) (hs : s.card = 6)
    (hp : ∀ p ∈ s.powersetCard 2, M.Indep (p : Set α))
    [DecidablePred fun t : Finset α => M.Indep (t : Set α)] :
    ((s.powersetCard 3).filter (fun t : Finset α => M.Indep (t : Set α))).card ≠ 14 := by
  classical
  intro hbad
  let D := (s.powersetCard 3).filter (fun t : Finset α => ¬ M.Indep (t : Set α))
  have hcard : D.card = 6 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := s.powersetCard 3) (p := fun t : Finset α => M.Indep (t : Set α))
    change ((s.powersetCard 3).filter (fun t : Finset α => M.Indep (t : Set α))).card + D.card = _ at h
    rw [card_powersetCard, hs] at h
    norm_num [Nat.choose] at h
    omega
  have hD {t : Finset α} : t ∈ D ↔ t ⊆ s ∧ t.card = 3 ∧ finiteRank M t ≤ 2 := by
    simp only [D, mem_filter, mem_powersetCard, indep_iff_rank]
    have hr := rank_le_card M t
    constructor
    · rintro ⟨⟨ht,hc⟩,hi⟩
      exact ⟨ht,hc,by omega⟩
    · rintro ⟨ht,hc,hr'⟩
      exact ⟨⟨ht,hc⟩,by omega⟩
  have merge {t u : Finset α} (ht : t ⊆ s) (hrt : finiteRank M t ≤ 2)
      (hru : finiteRank M u ≤ 2) (hc : 2 ≤ (t ∩ u).card) : finiteRank M (t ∪ u) ≤ 2 := by
    obtain ⟨p, hps, hpc⟩ := exists_subset_card_eq hc
    have hi := hp p (mem_powersetCard.mpr ⟨hps.trans <| inter_subset_left.trans ht, hpc⟩)
    have hpr := (indep_iff_rank M p).mp hi
    have := rank_mono M hps
    have := rank_submod M t u
    omega
  have bound {t : Finset α} (ht : t ⊆ s) (hr : finiteRank M t ≤ 2) : t.card ≤ 4 := by
    by_contra! hn
    obtain ⟨w, hwt, hwc⟩ := exists_subset_card_eq hn
    have hsub : w.powersetCard 3 ⊆ D := by
      intro a ha
      obtain ⟨haw, hac⟩ := mem_powersetCard.mp ha
      exact hD.mpr ⟨haw.trans (hwt.trans ht), hac, (rank_mono M (haw.trans hwt)).trans hr⟩
    have h := card_le_card hsub
    rw [card_powersetCard, hwc, hcard] at h
    norm_num [Nat.choose] at h
  obtain ⟨t, ht, u, hu, hne, hc⟩ :
      ∃ t ∈ D, ∃ u ∈ D, t ≠ u ∧ 2 ≤ (t ∩ u).card := by
    by_contra! h
    have hd : (D : Set (Finset α)).PairwiseDisjoint (fun t => t.powersetCard 2) := by
      intro t ht u hu hne
      apply Finset.disjoint_left.mpr
      intro p hpt hpu
      obtain ⟨hpt, hpc⟩ := mem_powersetCard.mp hpt
      obtain ⟨hpu, _⟩ := mem_powersetCard.mp hpu
      have := card_le_card (Finset.subset_inter hpt hpu)
      have := h t ht u hu hne
      omega
    have hin : D.biUnion (fun t => t.powersetCard 2) ⊆ s.powersetCard 2 := by
      intro p hp
      obtain ⟨t, ht, hpt⟩ := mem_biUnion.mp hp
      obtain ⟨hpt, hpc⟩ := mem_powersetCard.mp hpt
      exact mem_powersetCard.mpr ⟨hpt.trans (hD.mp ht).1, hpc⟩
    have hle := card_le_card hin
    rw [card_biUnion hd, sum_congr rfl (fun t ht => show (t.powersetCard 2).card = 3 by
      rw [card_powersetCard, (hD.mp ht).2.1]; decide), card_powersetCard, hs] at hle
    norm_num [hcard, Nat.choose] at hle
  obtain ⟨hts, htc, htr⟩ := hD.mp ht
  obtain ⟨hus, huc, hur⟩ := hD.mp hu
  let q := t ∪ u
  have hqs : q ⊆ s := Finset.union_subset hts hus
  have hqr : finiteRank M q ≤ 2 := merge hts htr hur hc
  have hqc : q.card = 4 := by
    have hlo : t.card < q.card := card_lt_card (lt_of_le_of_ne subset_union_left (by
      intro heq
      have hus' : u ⊆ t := heq ▸ (Finset.subset_union_right : u ⊆ t ∪ u)
      exact hne (eq_of_subset_of_card_le hus' (by omega)).symm))
    have := bound hqs hqr
    omega
  have htet : q.powersetCard 3 ⊆ D := by
    intro a ha
    obtain ⟨ha, hca⟩ := mem_powersetCard.mp ha
    exact hD.mpr ⟨ha.trans hqs, hca, (rank_mono M ha).trans hqr⟩
  have hrest : (D \ q.powersetCard 3).card = 2 := by
    rw [card_sdiff_of_subset htet, hcard, card_powersetCard, hqc]; decide
  obtain ⟨a, b, hab, hrest'⟩ := card_eq_two.mp hrest
  have outside {a : Finset α} (ha : a ∈ D \ q.powersetCard 3) :
      a ⊆ s ∧ a.card = 3 ∧ finiteRank M a ≤ 2 ∧ s \ q ⊆ a := by
    obtain ⟨haD, haq⟩ := mem_sdiff.mp ha
    obtain ⟨has, hac, har⟩ := hD.mp haD
    have hna : ¬ a ⊆ q := fun h => haq (mem_powersetCard.mpr ⟨h, hac⟩)
    have hint : (q ∩ a).card ≤ 1 := by
      by_contra! hn
      have hb := bound (union_subset hqs has) (merge hqs hqr har hn)
      have hlt : q.card < (q ∪ a).card := card_lt_card
        (lt_of_le_of_ne subset_union_left (fun h => hna <| h ▸ subset_union_right))
      omega
    have hsub : a \ q ⊆ s \ q := sdiff_subset_sdiff_left q has
    have hsq : (s \ q).card = 2 := by rw [card_sdiff_of_subset hqs, hs, hqc]
    have hc' := card_sdiff_add_card_inter a q
    rw [inter_comm] at hc'
    have heq := eq_of_subset_of_card_le hsub (by omega)
    exact ⟨has, hac, har, heq ▸ sdiff_subset⟩
  obtain ⟨has, hac, har, haout⟩ := outside (a := a) (by rw [hrest']; simp)
  obtain ⟨hbs, hbc, hbr, hbout⟩ := outside (a := b) (by rw [hrest']; simp)
  have hsq : (s \ q).card = 2 := by rw [card_sdiff_of_subset hqs, hs, hqc]
  have hur' : finiteRank M (a ∪ b) ≤ 2 := merge has har hbr (by
    have := card_le_card (Finset.subset_inter haout hbout); omega)
  have huc' : 4 ≤ (a ∪ b).card := by
    have hlt := card_lt_card (lt_of_le_of_ne (subset_union_left : a ⊆ a ∪ b) (by
      intro heq
      have hba : b ⊆ a := heq ▸ (Finset.subset_union_right : b ⊆ a ∪ b)
      exact hab (eq_of_subset_of_card_le hba (by omega)).symm))
    omega
  have hsub : q ∪ (a ∪ b) ⊆ s := union_subset hqs (union_subset has hbs)
  have hsize := card_le_card hsub
  have hint := card_union_add_card_inter q (a ∪ b)
  have hbound := bound hsub (merge hqs hqr hur' (by omega))
  have hlarge : s ⊆ q ∪ (a ∪ b) := by
    intro x hx
    by_cases h : x ∈ q
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_union_left _ (haout (mem_sdiff.mpr ⟨hx,h⟩)))
  have := card_le_card hlarge
  omega

#print axioms six_point_exclusion

/-- If all pairs are independent and precisely two triples are dependent, their
four-element supersets give two disjoint families of dependent quadruples. -/
theorem two_dependent_triples {α : Type*} (M : Matroid α) (s : Finset α)
    (hp : ∀ p ∈ s.powersetCard 2, M.Indep (p : Set α))
    [DecidablePred (fun t : Finset α => ¬ M.Indep (t : Set α))]
    (hthree : ((s.powersetCard 3).filter (fun t : Finset α => ¬ M.Indep (t : Set α))).card = 2) :
    2 * (s.card - 3) ≤
      ((s.powersetCard 4).filter (fun t : Finset α => ¬ M.Indep (t : Set α))).card := by
  classical
  let D (j : ℕ) := (s.powersetCard j).filter (fun t : Finset α => ¬ M.Indep (t : Set α))
  change (D 3).card = 2 at hthree
  change _ ≤ (D 4).card
  have memD {j : ℕ} {t : Finset α} : t ∈ D j ↔ t ⊆ s ∧ t.card = j ∧ ¬ M.Indep (t : Set α) := by
    simp only [D, mem_filter, mem_powersetCard, and_assoc]
  obtain ⟨a,b,hab,hD⟩ := card_eq_two.mp hthree
  obtain ⟨has,hac,had⟩ := memD.mp (show a ∈ D 3 by rw [hD]; simp)
  obtain ⟨hbs,hbc,hbd⟩ := memD.mp (show b ∈ D 3 by rw [hD]; simp)
  have hun : 4 ≤ (a ∪ b).card := by
    have hlt := card_lt_card (lt_of_le_of_ne (subset_union_left : a ⊆ a ∪ b) (by
      intro hh
      have hba : b ⊆ a := by rw [hh]; exact subset_union_right
      exact hab (eq_of_subset_of_card_le hba (by omega)).symm))
    omega
  have hinter : (a ∩ b).card ≤ 1 := by
    by_contra! hn
    obtain ⟨p,hpi,hpc⟩ := exists_subset_card_eq hn
    have hpr := (indep_iff_rank M p).mp (hp p (mem_powersetCard.mpr
      ⟨hpi.trans (inter_subset_left.trans has),hpc⟩))
    have hra := rank_le_card M a
    have hrb := rank_le_card M b
    rw [indep_iff_rank] at had hbd
    have hru := rank_submod M a b
    have hip := rank_mono M hpi
    have hr : finiteRank M (a ∪ b) ≤ 2 := by omega
    obtain ⟨w,hwu,hwc⟩ := exists_subset_card_eq hun
    have hs : w.powersetCard 3 ⊆ D 3 := by
      intro t ht
      obtain ⟨htw,htc⟩ := mem_powersetCard.mp ht
      refine memD.mpr ⟨htw.trans (hwu.trans (union_subset has hbs)),htc,?_⟩
      rw [indep_iff_rank]
      have := rank_mono M (htw.trans hwu)
      omega
    have hle := card_le_card hs
    rw [card_powersetCard,hwc,hthree] at hle
    norm_num [Nat.choose] at hle
  let F (t : Finset α) := (s \ t).image (fun e => insert e t)
  have hF {t : Finset α} (ht : t ∈ D 3) :
      F t ⊆ D 4 ∧ (F t).card = s.card - 3 := by
    obtain ⟨hts,htc,htd⟩ := memD.mp ht
    constructor
    · intro w hw
      obtain ⟨e,he,rfl⟩ := mem_image.mp hw
      obtain ⟨hes,het⟩ := mem_sdiff.mp he
      exact memD.mpr ⟨insert_subset hes hts,by rw [card_insert_of_notMem het,htc],
        fun hi => htd (hi.subset (show (t : Set α) ⊆ (insert e t : Finset α) from subset_insert _ _))⟩
    · change ((s \ t).image (fun e => insert e t)).card = _
      rw [card_image_of_injOn,card_sdiff_of_subset hts,htc]
      intro e he f _ hef
      change insert e t = insert f t at hef
      have hin : e ∈ insert f t := by rw [← hef]; exact mem_insert_self e t
      exact (mem_insert.mp hin).resolve_right (mem_sdiff.mp he).2
  have hfA := hF (show a ∈ D 3 by rw [hD]; simp)
  have hfB := hF (show b ∈ D 3 by rw [hD]; simp)
  have hdis : Disjoint (F a) (F b) := by
    apply Finset.disjoint_left.mpr
    intro w hwa hwb
    have hwc := (memD.mp (hfA.1 hwa)).2.1
    obtain ⟨e,_,he⟩ := mem_image.mp hwa
    obtain ⟨f,_,hf⟩ := mem_image.mp hwb
    have hau : a ⊆ w := he ▸ subset_insert e a
    have hbu : b ⊆ w := hf ▸ subset_insert f b
    have hle := card_le_card (union_subset hau hbu)
    have := card_union_add_card_inter a b
    omega
  have hle := card_le_card (union_subset hfA.1 hfB.1)
  rw [card_union_of_disjoint hdis,hfA.2,hfB.2] at hle
  omega

#print axioms two_dependent_triples



/-- The uniform matroid U(3,6), defined by the size of its independent sets. -/
noncomputable def uniformMatroid : Matroid (Fin 6) :=
  (IndepMatroid.ofFinite (Set.finite_univ : (Set.univ : Set (Fin 6)).Finite)
    (fun I => I.ncard ≤ 3) (by simp) (fun {_ _} hJ h => (Set.ncard_mono h).trans hJ)
    (fun {I J} _ hJ hlt => by
      obtain ⟨e, heJ, heI⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
      exact ⟨e, heJ, heI, by rw [Set.ncard_insert_of_notMem heI]; omega⟩)
    (fun {_} _ => Set.subset_univ _)).matroid

lemma uniform_indep (s : Finset (Fin 6)) :
    uniformMatroid.Indep (s : Set (Fin 6)) ↔ s.card ≤ 3 := by
  change (s : Set (Fin 6)).ncard ≤ 3 ↔ _
  simp

def basis : Finset (Fin 6) := {0, 1, 2}
def red (i : Fin 3) : Fin 6 := ⟨i.val + 3, by omega⟩
def circuit (i : Fin 3) := insert (red i) basis

theorem basis_isBase : uniformMatroid.IsBase (basis : Set (Fin 6)) := by
  rw [Matroid.isBase_iff_maximal_indep]
  refine ⟨(uniform_indep _).mpr (by decide), ?_⟩
  intro t ht hbt
  change t.ncard ≤ 3 at ht
  have hb : (basis : Set (Fin 6)).ncard = 3 := by
    rw [Set.ncard_coe_finset]; decide
  exact (Set.eq_of_subset_of_ncard_le hbt (by omega)).ge

theorem red_labels : (Finset.univ.image red) = Finset.univ \ basis := by decide

theorem fundamental_circuit (i : Fin 3) :
    (circuit i : Set (Fin 6)) = uniformMatroid.fundCircuit (red i) basis := by
  have hc : (circuit i).card = 4 := by fin_cases i <;> decide
  refine Matroid.IsCircuit.eq_fundCircuit_of_subset ?_ basis_isBase.indep ?_
  · rw [Matroid.isCircuit_iff_minimal_not_indep (show (circuit i : Set (Fin 6)) ⊆ Set.univ from Set.subset_univ _)]
    refine ⟨fun h => ?_, ?_⟩
    · have := (uniform_indep _).mp h
      omega
    · intro t ht hsub
      by_contra hn
      have hs : t ⊂ (circuit i : Set (Fin 6)) := lt_of_le_of_ne hsub (by
        rintro rfl; exact hn (Subset.rfl))
      have hlt := Set.ncard_lt_ncard hs
      rw [Set.ncard_coe_finset, hc] at hlt
      exact ht (show t.ncard ≤ 3 by omega)
  · simp [circuit]

/-- The example satisfies the loopless and coloop-free hypotheses. -/
theorem uniform_ground_conditions (e : Fin 6) :
    uniformMatroid.IsNonloop e ∧ ¬ uniformMatroid.IsColoop e := by
  constructor
  · apply Matroid.Indep.isNonloop
    simpa only [Finset.coe_singleton] using (uniform_indep {e}).mpr (by simp)
  · obtain ⟨i,he⟩ := (by decide : ∀ v : Fin 6, ∃ j : Fin 3, v ∈ circuit j) e
    have hc : uniformMatroid.IsCircuit (circuit i : Set (Fin 6)) := by
      rw [fundamental_circuit]
      apply basis_isBase.fundCircuit_isCircuit
      · exact Set.mem_univ _
      · exact (by decide : ∀ j : Fin 3, red j ∉ basis) i
    exact hc.not_isColoop_of_mem he

#print axioms uniform_ground_conditions

/-- Unique union and coordinate baselines in Definition 4.1. -/
def uniqueUnion (S : Finset (Fin 3)) : Finset (Fin 6) :=
  univ.filter (fun e => (S.filter (fun i => e ∈ circuit i)).card = 1)
def baseline (S : Finset (Fin 3)) (i : Fin 3) : ℕ := (circuit i ∩ uniqueUnion S).card

/-- Definition 4.9 with the zero-offset fibre at every independent unique union (§4.8). -/
def Truncated (a : Fin 3 → ℕ) : Prop :=
  ∀ S : Finset (Fin 3), S.Nonempty → (∀ i ∈ S, baseline S i ≤ a i) →
    (uniqueUnion S).card ≤ 3 ∧ ∀ i ∈ S, a i = baseline S i

instance (a : Fin 3 → ℕ) : Decidable (Truncated a) := by unfold Truncated; infer_instance

theorem exponent_bound {a : Fin 3 → ℕ} (ha : Truncated a) (i : Fin 3) : a i < 4 := by
  by_contra! hi
  have hb : baseline {i} i = 4 := by fin_cases i <;> decide
  have hd : (uniqueUnion {i}).card = 4 := by fin_cases i <;> decide
  have h := (ha {i} (singleton_nonempty i) (by simpa [hb])).1
  omega

/-- The singleton firings bound every exponent, so this finite set lists every solution. -/
def truncatedIdeal : Finset (Fin 3 → Fin 4) :=
  univ.filter (fun a => Truncated (fun i => (a i : ℕ)))

lemma truncatedIdeal_complete (a : Fin 3 → ℕ) :
    Truncated a ↔ ∃ v ∈ truncatedIdeal, ∀ i, (v i : ℕ) = a i := by
  constructor
  · intro h
    exact ⟨fun i => ⟨a i, exponent_bound h i⟩, mem_filter.mpr ⟨mem_univ _, h⟩, fun _ => rfl⟩
  · rintro ⟨v,hv,h⟩
    exact (funext h : (fun i => (v i : ℕ)) = a) ▸ (mem_filter.mp hv).2

def degree (v : Fin 3 → Fin 4) : ℕ := v 0 + (v 1 : ℕ) + (v 2 : ℕ)
def truncatedCoefficient (j : ℕ) : ℕ := (truncatedIdeal.filter (fun v => degree v = j)).card

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem truncated_coefficients :
    [truncatedCoefficient 0, truncatedCoefficient 1, truncatedCoefficient 2, truncatedCoefficient 3] =
      [1, 3, 6, 4] ∧ ∀ v ∈ truncatedIdeal, degree v ≤ 3 := by decide +kernel

/-- The four maximal monomials are the three pure cubes and the squarefree cubic. -/
def cubicGenerators : Finset (Fin 3 → Fin 4) :=
  insert (fun _ => 1) (univ.image (fun i j : Fin 3 => if j = i then (3 : Fin 4) else 0))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem truncated_ideal_is_pure :
    (∀ v : Fin 3 → Fin 4, v ∈ truncatedIdeal ↔ ∃ w ∈ cubicGenerators, ∀ i, v i ≤ w i) ∧
    (∀ w ∈ cubicGenerators, degree w = 3) := by decide +kernel

#print axioms truncated_ideal_is_pure
#print axioms basis_isBase
#print axioms red_labels
#print axioms fundamental_circuit
#print axioms truncatedIdeal_complete
#print axioms truncated_coefficients

namespace CorankTwo

open Finset

abbrev Ground (d : ℕ) := Fin d ⊕ Fin 2

/-- Uniform matroid on the disjoint union of d basis labels and two red labels. -/
noncomputable def uniform (d : ℕ) : Matroid (Ground d) :=
  (IndepMatroid.ofFinite (Set.finite_univ : (Set.univ : Set (Ground d)).Finite)
    (fun I => I.ncard ≤ d) (by simp) (fun {_ _} hJ h => (Set.ncard_mono h).trans hJ)
    (fun {I J} _ hJ hlt => by
      obtain ⟨e, heJ, heI⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
      exact ⟨e, heJ, heI, by rw [Set.ncard_insert_of_notMem heI]; omega⟩)
    (fun {_} _ => Set.subset_univ _)).matroid

def basis (d : ℕ) : Finset (Ground d) := univ.disjSum ∅
def circuit (d : ℕ) (i : Fin 2) : Finset (Ground d) := univ.disjSum {i}

lemma uniform_indep (d : ℕ) (s : Finset (Ground d)) :
    (uniform d).Indep (s : Set (Ground d)) ↔ s.card ≤ d := by
  change (s : Set (Ground d)).ncard ≤ d ↔ _
  simp

lemma red_labels (d : ℕ) :
    (univ : Finset (Fin 2)).image (Sum.inr : Fin 2 → Ground d) = univ \ basis d := by
  ext x
  rcases x with x | j <;> simp [basis]

lemma basis_isBase (d : ℕ) : (uniform d).IsBase (basis d : Set (Ground d)) := by
  have hcard : (basis d : Set (Ground d)).ncard = d := by
    rw [Set.ncard_coe_finset]
    simp only [basis, card_disjSum, card_univ, Fintype.card_fin, card_empty, add_zero]
  rw [Matroid.isBase_iff_maximal_indep]
  refine ⟨show (basis d : Set (Ground d)).ncard ≤ d from hcard.le, ?_⟩
  intro t ht hbt
  change t.ncard ≤ d at ht
  exact (Set.eq_of_subset_of_ncard_le hbt (by omega)).ge

lemma fundamental_circuit (d : ℕ) (i : Fin 2) :
    (circuit d i : Set (Ground d)) = (uniform d).fundCircuit (.inr i) (basis d) := by
  refine Matroid.IsCircuit.eq_fundCircuit_of_subset ?_ (basis_isBase d).indep ?_
  · rw [Matroid.isCircuit_iff_minimal_not_indep
      (show (circuit d i : Set (Ground d)) ⊆ Set.univ from Set.subset_univ _)]
    have hc : (circuit d i : Set (Ground d)).ncard = d + 1 := by simp [circuit]
    refine ⟨fun (h : (circuit d i : Set (Ground d)).ncard ≤ d) => by omega, ?_⟩
    intro t ht hsub
    by_contra hn
    have hs : t ⊂ (circuit d i : Set (Ground d)) :=
      lt_of_le_of_ne hsub (by rintro rfl; exact hn (Subset.rfl))
    have hlt := Set.ncard_lt_ncard hs
    exact ht (show t.ncard ≤ d by omega)
  · rintro (x | j) hx
    · exact Set.mem_insert_of_mem _ (by simp [basis])
    · have h : j = i := by simpa [circuit] using hx
      simp [h]

def uniqueUnion (d : ℕ) (S : Finset (Fin 2)) : Finset (Ground d) :=
  univ.filter (fun e => (S.filter (fun i => e ∈ circuit d i)).card = 1)
def baseline (d : ℕ) (S : Finset (Fin 2)) (i : Fin 2) :=
  ((circuit d i) ∩ uniqueUnion d S).card
def Truncated (d : ℕ) (a : Fin 2 → ℕ) : Prop :=
  ∀ S : Finset (Fin 2), S.Nonempty → (∀ i ∈ S, baseline d S i ≤ a i) →
    (uniqueUnion d S).card ≤ d ∧ ∀ i ∈ S, a i = baseline d S i

lemma singleton_union (d : ℕ) (i : Fin 2) : uniqueUnion d {i} = circuit d i := by
  ext x
  rw [uniqueUnion, mem_filter]
  simp only [mem_univ, true_and]
  by_cases hx : x ∈ circuit d i
  · have hf : ({i} : Finset (Fin 2)).filter (fun j => x ∈ circuit d j) = {i} :=
      filter_eq_self.mpr (by simpa using hx)
    simp [hf, hx]
  · have hf : ({i} : Finset (Fin 2)).filter (fun j => x ∈ circuit d j) = ∅ :=
      filter_eq_empty_iff.mpr (by simpa using hx)
    simp [hf, hx]

lemma full_union (d : ℕ) :
    uniqueUnion d univ = (∅ : Finset (Fin d)).disjSum (univ : Finset (Fin 2)) := by
  ext x
  rcases x with x | j
  · have hf : (univ : Finset (Fin 2)).filter (fun i => Sum.inl x ∈ circuit d i) = univ :=
      filter_eq_self.mpr (by simp [circuit])
    rw [uniqueUnion, mem_filter]
    simp [hf]
  · have hf : (univ : Finset (Fin 2)).filter (fun i => Sum.inr j ∈ circuit d i) = {j} := by
      ext i
      simp [circuit, eq_comm]
    rw [uniqueUnion, mem_filter]
    simp [hf]

lemma singleton_baseline (d : ℕ) (i : Fin 2) : baseline d {i} i = d+1 := by
  simp [baseline,singleton_union,circuit]

lemma full_baseline (d : ℕ) (i : Fin 2) : baseline d univ i = 1 := by
  have h : circuit d i ∩ uniqueUnion d univ = {Sum.inr i} := by
    rw [full_union]
    ext x
    rcases x with x | j <;> simp [circuit]
  rw [baseline,h,card_singleton]

lemma truncated_iff (d : ℕ) (hd : 2 ≤ d) (a : Fin 2 → ℕ) :
    Truncated d a ↔ (∀ i, a i ≤ d) ∧ (0 < a 0 → 0 < a 1 → a 0 = 1 ∧ a 1 = 1) := by
  constructor
  · intro h
    constructor
    · intro i
      by_contra! hx
      have hfire : ∀ j ∈ ({i} : Finset (Fin 2)), baseline d {i} j ≤ a j := by
        simpa [singleton_baseline] using hx
      have hz := (h {i} (singleton_nonempty _) hfire).1
      simp [singleton_union,circuit] at hz
    · intro h0 h1
      have hfire : ∀ j ∈ (univ : Finset (Fin 2)), baseline d univ j ≤ a j := by
        intro j _
        rw [full_baseline]
        fin_cases j <;> assumption
      have hz := (h univ univ_nonempty hfire).2
      exact ⟨by simpa [full_baseline] using hz 0 (mem_univ _),
             by simpa [full_baseline] using hz 1 (mem_univ _)⟩
  · rintro ⟨hb,hm⟩ S hne hf
    have hcases : ∀ S : Finset (Fin 2), S.Nonempty → S = {0} ∨ S = {1} ∨ S = univ := by decide
    rcases hcases S hne with rfl | rfl | rfl
    · have ht := hf 0 (mem_singleton_self _)
      rw [singleton_baseline] at ht
      have := hb 0
      omega
    · have ht := hf 1 (mem_singleton_self _)
      rw [singleton_baseline] at ht
      have := hb 1
      omega
    · have h0 := hf 0 (mem_univ _)
      have h1 := hf 1 (mem_univ _)
      rw [full_baseline] at h0 h1
      obtain ⟨hx,hy⟩ := hm h0 h1
      refine ⟨by simpa [full_union] using hd,?_⟩
      intro j _
      rw [full_baseline]
      fin_cases j <;> assumption

/-- The first exponent parametrizes all pairs in a fixed total degree. -/
theorem degree_coordinates (j : ℕ) (a : Fin 2 → ℕ) (hj : a 0 + a 1 = j) :
    ∃! x : ℕ, x ∈ range (j + 1) ∧ ∀ i, a i = if i = 0 then x else j - x := by
  refine ⟨a 0, ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp
    omega
  · intro y hy
    simpa using (hy.2 0).symm

/-- A degree-j monomial has exponent pair (x,j-x) for exactly one x between zero and j. -/
noncomputable def coefficient (d j : ℕ) : ℕ := by
  classical
  exact ((range (j+1)).filter (fun x => Truncated d (fun i => if i = 0 then x else j-x))).card

theorem coefficients (d : ℕ) (hd : 4 ≤ d) (j : ℕ) :
    coefficient d j = if j = 0 then 1 else if j = 1 then 2 else if j = 2 then 3
      else if j ≤ d then 2 else 0 := by
  classical
  have hc (x : ℕ) : Truncated d (fun i : Fin 2 => if i = 0 then x else j - x) ↔
      x ≤ d ∧ j-x ≤ d ∧ (0<x → 0<j-x → x=1 ∧ j-x=1) := by
    rw [truncated_iff d (by omega)]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    constructor
    · rintro ⟨ha,hm⟩
      exact ⟨by simpa using ha 0, by simpa using ha 1, hm⟩
    · rintro ⟨ha,hb,hm⟩
      refine ⟨?_,hm⟩
      intro i
      fin_cases i <;> simp_all
  unfold coefficient
  simp_rw [hc]
  by_cases hsmall : j ≤ 2
  · have he : (range (j+1)).filter (fun x => x ≤ d ∧ j-x ≤ d ∧
        (0<x → 0<j-x → x=1 ∧ j-x=1)) = range (j+1) := by
      ext x
      simp only [mem_filter,mem_range]
      omega
    rw [he,card_range]
    interval_cases j <;> simp
  by_cases hj : j ≤ d
  · have he : (range (j+1)).filter (fun x => x ≤ d ∧ j-x ≤ d ∧
        (0<x → 0<j-x → x=1 ∧ j-x=1)) = {0,j} := by
      ext x
      simp only [mem_filter,mem_range,mem_insert,mem_singleton]
      omega
    have hne : (0 : ℕ) ≠ j := by omega
    rw [he]
    simp [hne,hne.symm,show j ≠ 1 by omega,show j ≠ 2 by omega,hj]
  · have he : (range (j+1)).filter (fun x => x ≤ d ∧ j-x ≤ d ∧
        (0<x → 0<j-x → x=1 ∧ j-x=1)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro x hx hxv
      have := mem_range.mp hx
      omega
    rw [he]
    simp [show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega,hj]

#print axioms basis_isBase
#print axioms fundamental_circuit
#print axioms degree_coordinates
#print axioms coefficients

end CorankTwo


open Finset Polynomial
open scoped Classical Matroid
variable {α : Type*}

/-- The coefficient of degree `j` counts independent `j`-element subsets of `s`. -/
noncomputable def facePolynomial (M : Matroid α) (s : Finset α) : Polynomial ℤ := by
  classical
  exact ∑ I ∈ s.powerset, if M.Indep (I : Set α) then X ^ I.card else 0

private theorem face_split (M : Matroid α) (s : Finset α) (e : α) (he : e ∈ s)
    (hn : M.IsNonloop e) :
    facePolynomial M s = facePolynomial (M ＼ {e}) (s.erase e) +
      X * facePolynomial (M ／ {e}) (s.erase e) := by
  classical
  let t := s.erase e
  have h0 : e ∉ t := by simp [t]
  have h1 : insert e t = s := Finset.insert_erase he
  unfold facePolynomial
  change (∑ I ∈ s.powerset, _) = (∑ I ∈ t.powerset, _) + X * ∑ I ∈ t.powerset, _
  conv_lhs => rw [← h1]
  rw [sum_powerset_insert h0, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro I hI
    have heI := Finset.notMem_of_mem_powerset_of_notMem hI h0
    simp [Matroid.delete_indep_iff, heI]
  · apply Finset.sum_congr rfl
    intro I hI
    have heI := Finset.notMem_of_mem_powerset_of_notMem hI h0
    simp [hn.contractElem_indep_iff, heI, pow_succ, mul_comm, mul_ite]

private theorem face_coloop (M : Matroid α) (s : Finset α) (e : α) (he : e ∈ s)
    (hc : M.IsColoop e) :
    facePolynomial M s = (1 + X) * facePolynomial (M ／ {e}) (s.erase e) := by
  classical
  have h := Matroid.contract_eq_delete_of_subset_coloops
    (show ({e} : Set α) ⊆ M.coloops from Set.singleton_subset_iff.mpr hc)
  rw [face_split M s e he hc.isNonloop, ← h, add_mul, one_mul]

private theorem face_empty_base (M : Matroid α) (s : Finset α) (h : M.IsBase ∅) :
    facePolynomial M s = 1 := by
  classical
  have hI (I : Finset α) : M.Indep (I : Set α) ↔ I = ∅ := by
    rw [Matroid.empty_isBase_iff.mp h, Matroid.loopyOn_indep_iff]
    simp
  simp [facePolynomial, hI]

/-- Deletion and contraction determine the sign of the face enumerator at `-1`.
The sign is strict when the matroid has no coloops. -/
private theorem face_sign (s : Finset α) (M : Matroid α) (b : Finset α)
    (hE : M.E = (s : Set α)) (hb : M.IsBase (b : Set α)) :
    0 ≤ (-1 : ℤ) ^ b.card * (facePolynomial M s).eval (-1) ∧
      ((∀ e, ¬ M.IsColoop e) → 0 < (-1 : ℤ) ^ b.card * (facePolynomial M s).eval (-1)) := by
  classical
  induction s using Finset.strongInductionOn generalizing M b with
  | _ s ih =>
    obtain h | ⟨e, heb⟩ := b.eq_empty_or_nonempty
    · subst b
      simp only [Finset.coe_empty] at hb
      simp [face_empty_base M s hb]
    have hes : e ∈ s := by simpa [hE] using (hb.subset_ground heb)
    let t := s.erase e
    let C := M ／ ({e} : Set α)
    let D := M ＼ ({e} : Set α)
    have ht : t ⊂ s := Finset.erase_ssubset hes
    have hEC : C.E = (t : Set α) := by simp [C, t, hE]
    have hED : D.E = (t : Set α) := by simp [D, t, hE]
    have hn := hb.indep.isNonloop_of_mem heb
    by_cases hc : M.IsColoop e
    · rw [face_coloop M s e hes hc]
      simp only [eval_mul, eval_add, eval_one, eval_X, add_neg_cancel, zero_mul, mul_zero]
      exact ⟨le_rfl, fun hnone => False.elim (hnone e hc)⟩
    have hbC : C.IsBase ((b.erase e : Finset α) : Set α) := by
      apply hn.indep.contract_isBase_iff.mpr
      simpa [Finset.coe_erase, Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr heb)] using hb
    obtain ⟨B, hB, heB⟩ : ∃ B, M.IsBase B ∧ e ∉ B := by
      simpa [Matroid.isColoop_iff_forall_mem_isBase] using hc
    have hBfin : B.Finite := s.finite_toSet.subset (hE ▸ hB.subset_ground)
    let b' := hBfin.toFinset
    have hb' : (b' : Set α) = B := hBfin.coe_toFinset
    have hbD : D.IsBase (b' : Set α) := by
      rw [hb', Matroid.delete_isBase_iff]
      apply hB.isBasis_of_subset Set.sdiff_subset
      exact Set.subset_sdiff_singleton hB.subset_ground heB
    have hcards : b'.card = b.card := by
      have hboth := (show M.IsBase (b' : Set α) from hb' ▸ hB).ncard_eq_ncard_of_isBase hb
      simpa using hboth
    obtain ⟨hD, _⟩ := ih t ht D b' hED hbD
    obtain ⟨hC, hCpos⟩ := ih t ht C (b.erase e) hEC hbC
    have hpow : (-1 : ℤ) ^ b.card = -((-1 : ℤ) ^ (b.erase e).card) := by
      conv_lhs => rw [← Finset.card_erase_add_one heb, pow_succ]
      ring
    have heval :
        (-1 : ℤ) ^ b.card * (facePolynomial M s).eval (-1) =
        (-1 : ℤ) ^ b'.card * (facePolynomial D t).eval (-1) +
        (-1 : ℤ) ^ (b.erase e).card * (facePolynomial C t).eval (-1) := by
      rw [face_split M s e hes hn, eval_add, eval_mul, eval_X, hcards, hpow]
      dsimp [D, C, t]
      ring
    rw [heval]
    exact ⟨add_nonneg hD hC, fun hnone => add_pos_of_nonneg_of_pos hD
      (hCpos fun a ha => hnone a (Matroid.contract_isColoop_iff.mp ha).1)⟩

/-- Each factor `1 + X` can be removed by contracting a coloop, preserving a
matroid realization of the remaining face polynomial. -/
theorem normalize_face_polynomial (M : Matroid α) (s : Finset α) (hE : M.E = (s : Set α))
    (k : ℕ) (Q : Polynomial ℤ) (hF : facePolynomial M s = (1 + X)^k * Q) :
    ∃ (N : Matroid α) (t : Finset α), N.E = (t : Set α) ∧ facePolynomial N t = Q := by
  classical
  induction k generalizing M s with
  | zero => exact ⟨M, s, hE, by simpa using hF⟩
  | succ k ih =>
    have hzero : (facePolynomial M s).eval (-1) = 0 := by simp [hF, pow_succ]
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hfin : B.Finite := s.finite_toSet.subset (hE ▸ hB.subset_ground)
    have hb : M.IsBase (hfin.toFinset : Set α) := by simpa using hB
    obtain ⟨e, he⟩ : ∃ e, M.IsColoop e := by
      by_contra! hf
      have hh := (face_sign s M hfin.toFinset hE hb).2 hf
      simp [hzero] at hh
    have hes : e ∈ s := by simpa [hE] using he.mem_ground
    apply ih (M ／ {e}) (s.erase e) (by simp [hE])
    rw [face_coloop M s e hes he, pow_succ'] at hF
    have hne : (1 + X : Polynomial ℤ) ≠ 0 := by
      intro h
      have h' := congrArg (Polynomial.eval (0 : ℤ)) h
      simp at h'
    exact mul_left_cancel₀ hne (by simpa [mul_assoc] using hF)

#print axioms normalize_face_polynomial

/-- The inverse h-transform. The entries of the list are in increasing degree. -/
noncomputable def hExpansion (r : ℕ) (h : List ℕ) : Polynomial ℤ :=
  ((List.range h.length).map (fun j => (((h[j]?.getD 0 : ℕ) : Polynomial ℤ)) *
    X^j * (1+X)^(r-j))).sum

/-- Realization of a nonempty h-vector by the independence complex on its finite ground. -/
def HasHVector {α : Type*} (M : Matroid α) (s : Finset α) (h : List ℕ) : Prop :=
  M.E = (s : Set α) ∧ h ≠ [] ∧ h.length ≤ (M.eRk (s : Set α)).toNat + 1 ∧
    facePolynomial M s = hExpansion (M.eRk (s : Set α)).toNat h

private noncomputable def targetFaces : Polynomial ℤ := 1 + 6*X + 15*X^2 + 14*X^3

private theorem expansion_target (r : ℕ) (hr : 3 ≤ r) :
    hExpansion r [1,3,6,4] = (1+X)^(r-3) * targetFaces := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hr
  subst r
  change (1 : Polynomial ℤ) * X^0 * (1+X)^(3+k-0) + (3*X^1*(1+X)^(3+k-1) +
    (6*X^2*(1+X)^(3+k-2) + (4*X^3*(1+X)^(3+k-3) + 0))) = _
  rw [show 3+k-0 = k+3 by omega, show 3+k-1 = k+2 by omega,
    show 3+k-2 = k+1 by omega, show 3+k-3=k by omega]
  simp only [pow_add, targetFaces]
  ring

private noncomputable def levelFaces {α : Type*} (M : Matroid α) (s : Finset α) (j : ℕ) :
    Finset (Finset α) := by
  classical
  exact (s.powersetCard j).filter (fun I => M.Indep (I : Set α))

private theorem level_coeff {α : Type*} (M : Matroid α) (s : Finset α) (j : ℕ) :
    (facePolynomial M s).coeff j = ((levelFaces M s j).card : ℤ) := by
  classical
  rw [facePolynomial, finsetSum_coeff]
  let good : Finset α → Prop := fun I => M.Indep (I : Set α) ∧ I.card = j
  have hg : s.powerset.filter good = levelFaces M s j := by
    ext I
    simp [good,levelFaces,and_assoc,and_comm,and_left_comm]
  rw [← hg, natCast_card_filter]
  apply sum_congr rfl
  intro I _
  by_cases h : M.Indep (I : Set α) <;> simp [h,coeff_X_pow,eq_comm]

private theorem target_no_faces {α : Type*} (M : Matroid α) (s : Finset α)
    (bad : ∀ (t : Finset α) (_ : t.card = 6)
      (_ : ∀ p ∈ t.powersetCard 2, M.Indep (p : Set α)), (levelFaces M t 3).card ≠ 14)
    (h : facePolynomial M s = targetFaces) : False := by
  classical
  have coeffs (i : ℕ) := (level_coeff M s i).symm.trans (congrArg (fun p : Polynomial ℤ => p.coeff i) h)
  have c1 := coeffs 1
  have c2 := coeffs 2
  have c3 := coeffs 3
  norm_num [targetFaces, coeff_add, coeff_X_pow, coeff_ofNat_mul, coeff_X, Polynomial.coeff_one] at c1 c2 c3
  let t := s.filter (fun x => M.Indep ({x} : Set α))
  have ht : t.card = 6 := by
    have h1 : (levelFaces M s 1).card = 6 := by omega
    simpa [levelFaces,powersetCard_one,filter_map,Function.comp_def,t] using h1
  have same (j : ℕ) : levelFaces M s j = levelFaces M t j := by
    ext I
    simp only [levelFaces,mem_filter,mem_powersetCard]
    refine ⟨fun ⟨⟨hs,hh⟩,hi⟩ => ⟨⟨?_,hh⟩,hi⟩, fun ⟨⟨ht',hh⟩,hi⟩ =>
      ⟨⟨ht'.trans (filter_subset _ _),hh⟩,hi⟩⟩
    intro x hx
    exact mem_filter.mpr ⟨hs hx, hi.subset (Set.singleton_subset_iff.mpr hx)⟩
  rw [same] at c2 c3
  have eq : levelFaces M t 2 = t.powersetCard 2 :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_powersetCard,ht,show Nat.choose 6 2 = 15 by decide]; omega)
  apply bad t ht _ (by omega)
  intro p hp
  rw [← eq] at hp
  exact (mem_filter.mp hp).2

/-- The zero-offset degree sequence at the stated basis of U(3,6) is outside
the set of ordinary h-vectors of finite matroids, even allowing loops and coloops. -/
theorem question_7_2_counterexample {α : Type*} (M : Matroid α) (s : Finset α) :
    ¬ HasHVector M s
      [truncatedCoefficient 0, truncatedCoefficient 1, truncatedCoefficient 2, truncatedCoefficient 3] := by
  classical
  rw [truncated_coefficients.1]
  rintro ⟨hE, _, hr, hf⟩
  let r := (M.eRk (s : Set α)).toNat
  have hr' : 3 ≤ r := by change 4 ≤ r+1 at hr; omega
  obtain ⟨N,t,_,hN⟩ := normalize_face_polynomial M s hE (r-3) targetFaces
    (hf.trans (expansion_target r hr'))
  exact target_no_faces N t (fun u hu hp => six_point_exclusion N u hu hp) hN

#print axioms question_7_2_counterexample

/-- Terms beyond degree four in the h-vector contribute a multiple of X^5. -/
theorem corank_two_expansion (k : ℕ) (tail : List ℕ) :
    ∃ R : Polynomial ℤ,
      (1+X)^(k+6) - hExpansion (k+4) (1::2::3::2::2::tail) =
        (2 * (1+X)^k) * X^3 + (5 * (1+X)^k) * X^4 + X^5 * R := by
  let h := 1::2::3::2::2::tail
  let f (j : ℕ) : Polynomial ℤ :=
    ((h[j]?.getD 0 : ℕ) : Polynomial ℤ) * X^j * (1+X)^(k+4-j)
  have tail_div (n : ℕ) : ∃ Q : Polynomial ℤ,
      ((List.range (5+n)).map f).sum = ((List.range 5).map f).sum + X^5 * Q := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨Q,hQ⟩ := ih
      let a : Polynomial ℤ := (h[5+n]?.getD 0 : ℕ)
      let b : Polynomial ℤ := (1+X)^(k+4-(5+n))
      refine ⟨Q + a * X^n * b, ?_⟩
      rw [show 5+(n+1)=(5+n)+1 by omega, List.range_succ, List.map_append, List.sum_append, hQ]
      simp only [List.map_cons, List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      change _ + (a * X^(5+n) * b) = _
      rw [pow_add]
      ring
  obtain ⟨Q,hQ⟩ := tail_div tail.length
  have hlen : h.length = 5+tail.length := by simp [h]; omega
  have he : hExpansion (k+4) h = ((List.range 5).map f).sum + X^5 * Q := by
    change ((List.range h.length).map f).sum = _
    rw [hlen,hQ]
  have hcore : ((List.range 5).map f).sum =
      (1+X)^k*((1+X)^4 + 2*X*(1+X)^3 + 3*X^2*(1+X)^2 + 2*X^3*(1+X)+2*X^4) := by
    change (1 : Polynomial ℤ)*X^0*(1+X)^(k+4-0) + (2*X^1*(1+X)^(k+4-1) +
      (3*X^2*(1+X)^(k+4-2) + (2*X^3*(1+X)^(k+4-3) + (2*X^4*(1+X)^(k+4-4)+0)))) = _
    rw [show k+4-0=k+4 by omega,show k+4-1=k+3 by omega,show k+4-2=k+2 by omega,
      show k+4-3=k+1 by omega,show k+4-4=k by omega]
    simp only [pow_add]
    ring
  refine ⟨(1+X)^k * (6+X) - Q,?_⟩
  change (1+X)^(k+6) - hExpansion (k+4) h = _
  rw [he,hcore,pow_add]
  ring

/-- No matroid h-vector of any rank has the indicated initial five entries. -/
theorem corank_two_prefix_impossible {α : Type*} (M : Matroid α) (s : Finset α) (tail : List ℕ) :
    ¬ HasHVector M s (1::2::3::2::2::tail) := by
  classical
  rintro ⟨_,_,hlen,heq⟩
  let r := (M.eRk (s : Set α)).toNat
  have hr : 4 ≤ r := by
    change (1::2::3::2::2::tail).length ≤ r+1 at hlen
    simp only [List.length_cons] at hlen
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hr
  have hr' : r=k+4 := by omega
  change facePolynomial M s = hExpansion r _ at heq
  rw [hr'] at heq
  obtain ⟨R,hR⟩ := corank_two_expansion k tail
  rw [← heq] at hR
  have co (j : ℕ) := congrArg (fun P : Polynomial ℤ => P.coeff j) hR
  have c1 := co 1
  have c2 := co 2
  have c3 := co 3
  have c4 := co 4
  simp only [coeff_sub,coeff_add,coeff_mul_X_pow',coeff_X_pow_mul',coeff_ofNat_mul,
    coeff_one_add_X_pow,level_coeff] at c1 c2 c3 c4
  norm_num [Nat.choose_one_right] at c1 c2 c3 c4
  let t := s.filter (fun x => M.Indep ({x} : Set α))
  have ht : t.card = k+6 := by
    have h1 : (levelFaces M s 1).card = k+6 := by omega
    simpa [levelFaces,powersetCard_one,filter_map,Function.comp_def,t] using h1
  have same (j : ℕ) : levelFaces M s j = levelFaces M t j := by
    ext I
    simp only [levelFaces,mem_filter,mem_powersetCard]
    refine ⟨fun ⟨⟨hs,hh⟩,hi⟩ => ⟨⟨?_,hh⟩,hi⟩, fun ⟨⟨ht',hh⟩,hi⟩ =>
      ⟨⟨ht'.trans (filter_subset _ _),hh⟩,hi⟩⟩
    intro x hx
    exact mem_filter.mpr ⟨hs hx, hi.subset (Set.singleton_subset_iff.mpr hx)⟩
  rw [same] at c2 c3 c4
  have hp : ∀ p ∈ t.powersetCard 2, M.Indep (p : Set α) := by
    have eq : levelFaces M t 2 = t.powersetCard 2 :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_powersetCard,ht]; omega)
    intro p hp
    rw [← eq] at hp
    exact (mem_filter.mp hp).2
  let D (j : ℕ) := (t.powersetCard j).filter (fun I : Finset α => ¬ M.Indep (I : Set α))
  have partition (j : ℕ) : (levelFaces M t j).card + (D j).card = (k+6).choose j := by
    rw [← ht,← card_powersetCard]
    exact Finset.card_filter_add_card_filter_not _
  have p3 := partition 3
  have p4 := partition 4
  have hthree : (D 3).card = 2 := by omega
  have hfour : 2*(t.card-3) ≤ (D 4).card := two_dependent_triples M t hp hthree
  rw [ht] at hfour
  omega

#print axioms corank_two_prefix_impossible

#print axioms corank_two_expansion

namespace CorankTwo

/-- The computed truncated degree sequence, up to the last occupied degree. -/
noncomputable def truncatedVector (d : ℕ) : List ℕ :=
  (List.range (d+1)).map (coefficient d)

private theorem vector_prefix (d : ℕ) (hd : 4 ≤ d) :
    (truncatedVector d).take 5 = [1,2,3,2,2] := by
  rw [truncatedVector, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
  change [coefficient d 0, coefficient d 1, coefficient d 2, coefficient d 3, coefficient d 4] = _
  simp [coefficients d hd, hd, show 3 ≤ d by omega]

/-- Every uniform matroid of corank two and rank at least four also answers Question 7.2. -/
theorem all_ranks_counterexample {α : Type*} (d : ℕ) (hd : 4 ≤ d) (M : Matroid α) (s : Finset α) :
    ¬ HasHVector M s (truncatedVector d) := by
  have split := List.take_append_drop 5 (truncatedVector d)
  rw [vector_prefix d hd] at split
  rw [← split]
  exact corank_two_prefix_impossible M s _

#print axioms all_ranks_counterexample
end CorankTwo

end UniformSix
end SuHoOh2026
