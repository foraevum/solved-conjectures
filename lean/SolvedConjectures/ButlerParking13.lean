module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Perm

/-! # Lucky parking spots (Butler et al., Conjecture 13)

Preferences, car arrival indices and spots in the parking model are zero-based.
In the correction polynomial the paper's one-based spot is `d + 2`. -/

@[expose] public section

namespace ButlerParking13

open Polynomial Finset
open scoped Polynomial BigOperators

/-- The parking outcome is a permutation of spots in arrival order. Every spot
between a car's preference and its destination was occupied on arrival. -/
def Parks {n : ℕ} (p : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, p i ≤ σ i ∧ ∀ s, p i ≤ s → s < σ i → ∃ k < i, σ k = s

/-- Two successful runs with the same preferences have the same outcome. -/
theorem parks_unique {n : ℕ} {p : Fin n → Fin n} {σ τ : Equiv.Perm (Fin n)}
    (hs : Parks p σ) (ht : Parks p τ) : σ = τ := by
  apply Equiv.ext
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply le_antisymm
    · by_contra! h
      obtain ⟨k, hk, he⟩ := (hs i).2 _ (ht i).1 h
      rw [ih k hk] at he
      exact hk.ne (τ.injective he)
    · by_contra! h
      obtain ⟨k, hk, he⟩ := (ht i).2 _ (hs i).1 h
      rw [← ih k hk] at he
      exact hk.ne (σ.injective he)

def Lucky {n : ℕ} (p : Fin n → Fin n) (s : Fin n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), Parks p σ ∧ p (σ.symm s) = s

noncomputable def luckyCount (n : ℕ) (s : Fin n) : ℕ := by
  classical
  exact (univ.filter (fun p : Fin n → Fin n => Lucky p s)).card

theorem first_lucky {n : ℕ} (p : Fin (n+1) → Fin (n+1)) :
    Lucky p 0 ↔ ∃ σ, Parks p σ := by
  constructor
  · rintro ⟨σ, h, _⟩
    exact ⟨σ, h⟩
  · rintro ⟨σ, h⟩
    refine ⟨σ, h, le_antisymm ?_ (Fin.zero_le _)⟩
    simpa using (h (σ.symm 0)).1

/-- Allowed preferences for car i when the outcome is σ and spot s is lucky. -/
noncomputable def choices {n : ℕ} (s : Fin n) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun x => (x ≤ σ i ∧ ∀ v, x ≤ v → v < σ i → ∃ k < i, σ k = v) ∧
    (i = σ.symm s → x = s))

private theorem mem_choices {n : ℕ} (s : Fin n) (σ : Equiv.Perm (Fin n))
    (p : Fin n → Fin n) :
    p ∈ Fintype.piFinset (choices s σ) ↔ Parks p σ ∧ p (σ.symm s) = s := by
  classical
  simp only [Fintype.mem_piFinset, choices, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    exact ⟨fun i => (h i).1, (h _).2 rfl⟩
  · rintro ⟨h, hs⟩ i
    exact ⟨h i, fun he => by simpa only [he] using hs⟩

/-- Exact count of successful labeled words with a lucky marked spot as a sum
over their disjoint outcomes. Each factor independently counts one preference. -/
theorem luckyCount_by_outcome {n : ℕ} (s : Fin n) :
    luckyCount n s = ∑ σ : Equiv.Perm (Fin n), ∏ i, (choices s σ i).card := by
  classical
  unfold luckyCount
  have he : (univ.filter (fun p : Fin n → Fin n => Lucky p s)) =
      univ.biUnion (fun σ : Equiv.Perm (Fin n) => Fintype.piFinset (choices s σ)) := by
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨σ, hs, hl⟩ := (Finset.mem_filter.mp hp).2
      exact mem_biUnion.mpr ⟨σ, mem_univ _, (mem_choices s σ p).2 ⟨hs, hl⟩⟩
    · intro hp
      obtain ⟨σ, _, hm⟩ := mem_biUnion.mp hp
      exact Finset.mem_filter.mpr ⟨mem_univ _, ⟨σ, (mem_choices s σ p).1 hm⟩⟩
  rw [he, card_biUnion]
  · simp
  · intro σ _ τ _ hστ
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hστ (parks_unique ((mem_choices _ _ _).1 hp).1 ((mem_choices _ _ _).1 hq).1)

/-- A run on a short street can discard cars at its right endpoint. A vacant
destination was the first available one, and an overflow had no available spot. -/
structure ShortRun {A S : Type*} [LinearOrder A] [LinearOrder S]
    (p : A → S) (out : A → Option S) : Prop where
  unique : ∀ i k s, out i = some s → out k = some s → i = k
  forward : ∀ i s, out i = some s → p i ≤ s
  skipped : ∀ i s, out i = some s → ∀ v, p i ≤ v → v < s →
    ∃ k < i, out k = some v
  overflow : ∀ i, out i = none → ∀ v, p i ≤ v → ∃ k < i, out k = some v

namespace Greedy

variable {A S : Type*} [LinearOrder A] [WellFoundedLT A] [LinearOrder S] [Fintype S]

noncomputable def candidates (p : A → S) (i : A)
    (previous : (k : A) → k < i → Option S) : Finset S := by
  classical
  exact univ.filter (fun s => p i ≤ s ∧ ∀ k (hk : k < i), previous k hk ≠ some s)

def first (F : Finset S) : Option S :=
  if h : F.Nonempty then some (F.min' h) else none

/-- The greedy arrival algorithm on a finite street, with overflow discarded. -/
noncomputable def execute (p : A → S) : A → Option S :=
  WellFoundedLT.fix (motive := fun _ => Option S) (fun i prev => first (candidates p i prev))

private noncomputable def free (p : A → S) (i : A) :=
  candidates p i (fun k _ => execute p k)

private theorem execute_eq (p : A → S) (i : A) : execute p i = first (free p i) :=
  WellFoundedLT.fix_eq _ _

private theorem free_iff (p : A → S) (i : A) (s : S) :
    s ∈ free p i ↔ p i ≤ s ∧ ∀ k < i, execute p k ≠ some s := by
  classical
  simp only [free, candidates, mem_filter, mem_univ, true_and]

private theorem least {p : A → S} {i : A} {s : S} (hs : execute p i = some s) :
    s ∈ free p i ∧ ∀ v ∈ free p i, s ≤ v := by
  rw [execute_eq, first] at hs
  split at hs
  next h =>
    rw [← Option.some.inj hs]
    exact ⟨min'_mem _ h, fun v hv => min'_le _ v hv⟩
  next => contradiction

theorem valid (p : A → S) : ShortRun p (execute p) := by
  classical
  constructor
  · intro i k s hi hk
    rcases lt_trichotomy i k with h | h | h
    · exact (((free_iff p k s).1 (least hk).1).2 i h hi).elim
    · exact h
    · exact (((free_iff p i s).1 (least hi).1).2 k h hk).elim
  · intro i s hs
    exact ((free_iff p i s).1 (least hs).1).1
  · intro i s hs v hp hv
    by_contra! older
    exact hv.not_ge ((least hs).2 v ((free_iff p i v).2 ⟨hp, older⟩))
  · intro i hi v hp
    by_contra! older
    have hm := (free_iff p i v).2 ⟨hp, older⟩
    have hn : (free p i).Nonempty := ⟨v, hm⟩
    rw [execute_eq, first, dite_eq_left hn] at hi
    contradiction

end Greedy

/-- The discard-on-overflow parking rule also determines a unique run. -/
theorem ShortRun.deterministic {A S : Type*} [LinearOrder A] [WellFoundedLT A]
    [LinearOrder S] {p : A → S} {out other : A → Option S}
    (u : ShortRun p out) (v : ShortRun p other) : out = other := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    cases ho : out i with
    | none =>
      cases ht : other i with
      | none => rfl
      | some t =>
        obtain ⟨k, hk, he⟩ := u.overflow i ho t (v.forward i t ht)
        rw [ih k hk] at he
        exact (hk.ne (v.unique k i t he ht)).elim
    | some s =>
      cases ht : other i with
      | none =>
        obtain ⟨k, hk, he⟩ := v.overflow i ht s (u.forward i s ho)
        rw [← ih k hk] at he
        exact (hk.ne (u.unique k i s he ho)).elim
      | some t =>
        rcases lt_trichotomy s t with hlt | heq | hgt
        · obtain ⟨k, hk, he⟩ := v.skipped i t ht s (u.forward i s ho) hlt
          rw [← ih k hk] at he
          exact (hk.ne (u.unique k i s he ho)).elim
        · rw [heq]
        · obtain ⟨k, hk, he⟩ := u.skipped i s ho t (v.forward i t ht) hgt
          rw [ih k hk] at he
          exact (hk.ne (v.unique k i t he ht)).elim

/-- Increasing relabeling preserves the first-vacant-spot rule. This applies
both to a subsequence of car labels and to a translated interval of spots. -/
theorem ShortRun.reindex {A A' S S' : Type*} [LinearOrder A] [LinearOrder A']
    [LinearOrder S] [LinearOrder S'] {p : A → S} {out : A → Option S}
    (run : ShortRun p out) (e : A' ≃o A) (f : S ≃o S') :
    ShortRun (fun i => f (p (e i))) (fun i => (out (e i)).map f) := by
  have landing (i : A') (v : S') :
      (out (e i)).map f = some v ↔ out (e i) = some (f.symm v) := by
    cases out (e i) with
    | none => simp
    | some u =>
      simp only [Option.map_some, Option.some.injEq]
      exact f.toEquiv.eq_symm_apply.symm
  constructor
  · intro i k s hi hk
    exact e.injective (run.unique _ _ _ ((landing i s).1 hi) ((landing k s).1 hk))
  · intro i s hs
    simpa using f.monotone (run.forward (e i) _ ((landing i s).1 hs))
  · intro i s hs v hp hv
    obtain ⟨k, hk, he⟩ := run.skipped (e i) _ ((landing i s).1 hs) (f.symm v)
      (by simpa using f.symm.monotone hp) (f.symm.strictMono hv)
    exact ⟨e.symm k, by simpa using e.symm.strictMono hk,
      (landing _ _).2 (by simpa using he)⟩
  · intro i ho v hp
    have he : out (e i) = none := by simpa using ho
    obtain ⟨k, hk, hv⟩ := run.overflow (e i) he (f.symm v) (by simpa using f.symm.monotone hp)
    exact ⟨e.symm k, by simpa using e.symm.strictMono hk,
      (landing _ _).2 (by simpa using hv)⟩

theorem Greedy.execute_reindex {A A' S S' : Type*} [LinearOrder A] [LinearOrder A']
    [WellFoundedLT A] [WellFoundedLT A'] [LinearOrder S] [LinearOrder S']
    [Fintype S] [Fintype S'] (p : A → S) (e : A' ≃o A) (f : S ≃o S') :
    execute (fun i => f (p (e i))) = fun i => (execute p (e i)).map f :=
  (valid _).deterministic ((valid p).reindex e f)

theorem Parks.shortRun {n : ℕ} {p : Fin n → Fin n} {σ : Equiv.Perm (Fin n)}
    (h : Parks p σ) : ShortRun p (fun i => some (σ i)) where
  unique _ _ _ h₁ h₂ := σ.injective (Option.some.inj (h₁.trans h₂.symm))
  forward i _ hs := Option.some.inj hs ▸ (h i).1
  skipped i _ hs v hp hv := by
    have hv' : v < σ i := by simpa only [Option.some.inj hs] using hv
    obtain ⟨k, hk, he⟩ := (h i).2 v hp hv'
    exact ⟨k, hk, congrArg some he⟩
  overflow _ hnone := by cases hnone

/-- Record only destinations in the first j spots. A car exiting that prefix
is represented by none. -/
def restrictSpot {n : ℕ} (j : ℕ) (s : Fin n) : Option {x : Fin n // x.val < j} :=
  if hs : s.val < j then some ⟨s, hs⟩ else none

private theorem restrictSpot_some {n j : ℕ} (x : Fin n) (s : {v : Fin n // v.val < j}) :
    restrictSpot j x = some s ↔ x = s.val := by
  constructor
  · intro hm
    unfold restrictSpot at hm
    split at hm
    · exact congrArg Subtype.val (Option.some.inj hm)
    · contradiction
  · rintro rfl
    simp [restrictSpot, s.property]

/-- Restricting an actual successful run to the cars preferring the initial
segment gives a valid short-street run, with the original arrival order. -/
theorem Parks.restrict {n : ℕ} {p : Fin n → Fin n} {σ : Equiv.Perm (Fin n)}
    (h : Parks p σ) (j : ℕ) :
    ShortRun (fun i : {k : Fin n // (p k).val < j} =>
      (⟨p i.val, i.property⟩ : {s : Fin n // s.val < j}))
      (fun i => restrictSpot j (σ i.val)) := by
  have prior (i : Fin n) (v : {s : Fin n // s.val < j})
      (hp : p i ≤ v.val) (hv : v.val < σ i) :
      ∃ k : {k : Fin n // (p k).val < j},
        k.val < i ∧ restrictSpot j (σ k.val) = some v := by
    obtain ⟨k, hk, hs⟩ := (h i).2 v.val hp hv
    have hpk : (p k).val ≤ (σ k).val := (h k).1
    rw [hs] at hpk
    exact ⟨⟨k, hpk.trans_lt v.property⟩, hk, (restrictSpot_some _ _).2 hs⟩
  constructor
  · intro i k s hi hk
    exact Subtype.ext (σ.injective (((restrictSpot_some _ _).1 hi).trans
      ((restrictSpot_some _ _).1 hk).symm))
  · intro i s hs
    change p i.val ≤ s.val
    exact ((restrictSpot_some _ _).1 hs) ▸ (h i.val).1
  · intro i s hs v hp hv
    apply prior _ _ hp
    rw [(restrictSpot_some _ _).1 hs]
    exact hv
  · intro i ho v hp
    apply prior _ _ hp
    have hout : ¬ (σ i.val).val < j := by
      intro hh
      simp [restrictSpot, hh] at ho
    exact Fin.lt_def.mpr (v.property.trans_le (le_of_not_gt hout))

/-- Every spot in the marked prefix is filled by a car in the restricted run. -/
theorem Parks.restrict_fills {n : ℕ} {p : Fin n → Fin n} {σ : Equiv.Perm (Fin n)}
    (h : Parks p σ) (j : ℕ) (s : {s : Fin n // s.val < j}) :
    ∃ i : {k : Fin n // (p k).val < j}, restrictSpot j (σ i.val) = some s := by
  obtain ⟨k, hk⟩ := σ.surjective s.val
  have hpk : (p k).val ≤ (σ k).val := (h k).1
  rw [hk] at hpk
  exact ⟨⟨k, hpk.trans_lt s.property⟩, (restrictSpot_some _ _).2 hk⟩

/-- A final hole is a barrier. Every car preferring its weak left parks
strictly to its left. Cars preferring its right cannot cross back. -/
theorem hole_barrier {A : Type*} [Fintype A] [LinearOrder A] {j : ℕ} {p : A → Fin j} {out : A → Option (Fin j)}
    (run : ShortRun p out) (h : Fin j) (vacant : ∀ i, out i ≠ some h) (i : A) :
    p i ≤ h ↔ ∃ s < h, out i = some s := by
  constructor
  · intro hip
    cases ho : out i with
    | none =>
      obtain ⟨k, _, he⟩ := run.overflow i ho h hip
      exact (vacant k he).elim
    | some s =>
      refine ⟨s, ?_, rfl⟩
      by_contra! hle
      rcases hle.eq_or_lt with he | hlt
      · exact vacant i (by simpa only [he] using ho)
      · obtain ⟨k, _, he⟩ := run.skipped i s ho h hip hlt
        exact vacant k he
  · rintro ⟨s, hs, ho⟩
    exact (run.forward i s ho).trans hs.le

/-- No car can have preferred a final hole. -/
theorem no_preference_for_hole {A : Type*} [Fintype A] [LinearOrder A] {j : ℕ} {p : A → Fin j}
    {out : A → Option (Fin j)} (run : ShortRun p out) (h : Fin j)
    (vacant : ∀ i, out i ≠ some h) (i : A) : p i ≠ h := by
  intro he
  obtain ⟨s, hs, ho⟩ := (hole_barrier run h vacant i).1 he.le
  exact hs.not_ge (by simpa only [he] using run.forward i s ho)

/-- The first hole at zero-based position h has exactly h earlier-preference
labels. Their final positions give a bijection to the initial segment. -/
theorem first_hole_card {A : Type*} [Fintype A] [LinearOrder A] {j : ℕ} {p : A → Fin j} {out : A → Option (Fin j)}
    (run : ShortRun p out) (h : Fin j) (vacant : ∀ i, out i ≠ some h)
    (first : ∀ s < h, ∃ i, out i = some s) :
    (univ.filter (fun i => p i < h)).card = h.val := by
  classical
  let dest (i : A) : Fin j := (out i).getD h
  have hd (i : A) (hi : p i < h) : dest i < h ∧ out i = some (dest i) := by
    obtain ⟨s, hs, ho⟩ := (hole_barrier run h vacant i).1 hi.le
    simpa [dest, ho] using (show s < h ∧ some s = some s from ⟨hs, rfl⟩)
  calc
    _ = (Iio h).card := by
      apply card_bij (fun i _ => dest i)
      · intro i hi
        exact mem_Iio.mpr (hd i (mem_filter.mp hi).2).1
      · intro a ha b hb he
        exact run.unique a b _ ((hd a (mem_filter.mp ha).2).2.trans (congrArg some he))
          (hd b (mem_filter.mp hb).2).2
      · intro s hs
        obtain ⟨i, hi⟩ := first s (mem_Iio.mp hs)
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, (run.forward i s hi).trans_lt
          (mem_Iio.mp hs)⟩, by simp [dest, hi]⟩
    _ = _ := Fin.card_Iio h

/-- An overfull prefix street fills precisely when every initial segment
receives at least as many preferences as its length. This condition depends
only on the multiset of preferences. -/
theorem fills_iff_prefix_capacity {A : Type*} [Fintype A] [LinearOrder A] {j : ℕ} {p : A → Fin j} {out : A → Option (Fin j)}
    (run : ShortRun p out) :
    (∀ s, ∃ i, out i = some s) ↔
      ∀ v : Fin j, v.val + 1 ≤ (univ.filter (fun i => p i ≤ v)).card := by
  classical
  constructor
  · intro fills v
    choose car hcar using fills
    rw [← Fin.card_Iic v]
    apply card_le_card_of_injOn car
    · intro s hs
      exact mem_filter.mpr ⟨mem_univ _, (run.forward _ _ (hcar s)).trans (mem_Iic.mp hs)⟩
    · intro a _ b _ hab
      have eq := hcar a
      rw [hab] at eq
      exact Option.some.inj (eq.symm.trans (hcar b))
  · intro capacity
    by_contra! missing
    obtain ⟨s, hs⟩ := missing
    let holes := univ.filter (fun v : Fin j => ∀ i, out i ≠ some v)
    have hne : holes.Nonempty := ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
    let h := holes.min' hne
    have vacant := (mem_filter.mp (show h ∈ holes from min'_mem holes hne)).2
    have first (v : Fin j) (hv : v < h) : ∃ i, out i = some v := by
      by_contra! hnone
      have hm : v ∈ holes := mem_filter.mpr ⟨mem_univ _, hnone⟩
      exact hv.not_ge (holes.min'_le v hm)
    have equal : univ.filter (fun i => p i ≤ h) = univ.filter (fun i => p i < h) := by
      apply Finset.ext
      intro i
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hi => hi.lt_of_ne (no_preference_for_hole run h vacant i), le_of_lt⟩
    have hcap := capacity h
    rw [equal, first_hole_card run h vacant first] at hcap
    omega

/-- Every filled location in a set gives a distinct label from any set
containing all its occupants. -/
private theorem occupied_bound {A : Type*} [Fintype A] [LinearOrder A] {j : ℕ} (out : A → Option (Fin j))
    (S : Finset (Fin j)) (T : Finset (A))
    (h : ∀ s ∈ S, ∃ i ∈ T, out i = some s) : S.card ≤ T.card := by
  classical
  let f (s : S) : T := ⟨(h s s.property).choose, (h s s.property).choose_spec.1⟩
  apply card_le_card_of_injective (f := f)
  intro a b he
  have ha : out (f a).val = some a.val := (h a a.property).choose_spec.2
  have hb : out (f b).val = some b.val := (h b b.property).choose_spec.2
  rw [he] at ha
  exact Subtype.ext (Option.some.inj (ha.symm.trans hb))

/-- All cars park precisely when no suffix receives more preferences than
its capacity. No restriction on the relative order of labels is needed. -/
theorem parks_iff_suffix_capacity {A : Type*} [Fintype A] [LinearOrder A] {j : ℕ} {p : A → Fin j} {out : A → Option (Fin j)}
    (run : ShortRun p out) :
    (∀ i, ∃ s, out i = some s) ↔ ∀ k : ℕ,
      (univ.filter (fun i => k ≤ (p i).val)).card ≤
      (univ.filter (fun s : Fin j => k ≤ s.val)).card := by
  classical
  constructor
  · intro allPark k
    choose dest hd using allPark
    apply card_le_card_of_injOn dest
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (run.forward i _ (hd i))⟩
    · intro a _ b _ hab
      have ha := hd a
      rw [hab] at ha
      exact run.unique a b _ ha (hd b)
  · intro cap
    have hmj : Fintype.card A ≤ j := by simpa using cap 0
    by_contra! missing
    obtain ⟨c, hnone⟩ := missing
    have hc : out c = none := by
      cases ht : out c with
      | none => rfl
      | some s => exact (hnone s ht).elim
    let holes := univ.filter (fun s : Fin j => ∀ i, out i ≠ some s)
    have hh : holes.Nonempty := by
      by_contra hn
      have hbound := occupied_bound out univ (univ.erase c) (by
        intro s _
        have hf : ∃ i, out i = some s := by
          by_contra! h
          exact hn ⟨s, mem_filter.mpr ⟨mem_univ _, h⟩⟩
        obtain ⟨i, hi⟩ := hf
        have hne : i ≠ c := by rintro rfl; rw [hc] at hi; contradiction
        exact ⟨i, mem_erase.mpr ⟨hne, mem_univ _⟩, hi⟩)
      simp only [card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin] at hbound
      have hcm : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨c⟩
      omega
    let h := holes.max' hh
    have vacant := (mem_filter.mp (show h ∈ holes from max'_mem holes hh)).2
    let right := univ.filter (fun i => h < p i)
    have hcr : c ∈ right := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      by_contra! hl
      obtain ⟨s, _, he⟩ := (hole_barrier run h vacant c).1 hl
      exact hnone s he
    have bound := occupied_bound out (Ioi h) (right.erase c) (by
      intro s hs
      have hh' : ∃ i, out i = some s := by
        by_contra! hn
        exact (mem_Ioi.mp hs).not_ge (holes.le_max' s (mem_filter.mpr ⟨mem_univ _, hn⟩))
      obtain ⟨i, hi⟩ := hh'
      have hne : i ≠ c := by rintro rfl; exact hnone s hi
      refine ⟨i, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, hi⟩
      by_contra! hp
      obtain ⟨v, hv, he⟩ := (hole_barrier run h vacant i).1 hp
      have heq : v = s := Option.some.inj (he.symm.trans hi)
      exact hv.not_gt (by simpa only [heq] using mem_Ioi.mp hs))
    have upper : right.card ≤ (Ioi h).card := by
      have eq : univ.filter (fun s : Fin j => h.val+1 ≤ s.val) = Ioi h := by
        ext s
        simp only [mem_filter, mem_univ, true_and, mem_Ioi, Fin.lt_def, Nat.succ_le_iff]
      rw [← eq]
      simpa only [right, Fin.lt_def, Nat.succ_le_iff] using cap (h.val+1)
    rw [card_erase_of_mem hcr] at bound
    have hpos := Finset.card_pos.mpr (show right.Nonempty from ⟨_, hcr⟩)
    omega

/-- On a square street, a successful run yields the destination permutation
in the journal's definition, and conversely. -/
theorem exists_parks_iff_all {n : ℕ} (p : Fin n → Fin n) :
    (∃ σ, Parks p σ) ↔ ∀ i, ∃ s, Greedy.execute p i = some s := by
  classical
  have run := Greedy.valid p
  constructor
  · rintro ⟨σ, hs⟩ i
    exact ⟨σ i, congrFun (run.deterministic hs.shortRun) i⟩
  · intro ha
    choose dest hd using ha
    have hinj : Function.Injective dest := by
      intro i k he
      exact run.unique i k _ ((hd i).trans (congrArg some he)) (hd k)
    let σ := Equiv.ofBijective dest hinj.bijective_of_finite
    refine ⟨σ, fun i => ⟨run.forward i _ (hd i), ?_⟩⟩
    intro v hp hv
    obtain ⟨k, hk, hv'⟩ := run.skipped i _ (hd i) v hp hv
    exact ⟨k, hk, Option.some.inj ((hd k).symm.trans hv')⟩

theorem success_iff_prefix {n : ℕ} (p : Fin n → Fin n) :
    (∃ σ, Parks p σ) ↔ ∀ v : Fin n,
      v.val+1 ≤ (univ.filter (fun i => p i ≤ v)).card := by
  constructor
  · rintro ⟨σ, hs⟩
    exact (fills_iff_prefix_capacity hs.shortRun).1
      (fun s => ⟨σ.symm s, congrArg some (σ.apply_symm_apply s)⟩)
  · intro hp
    have fills := (fills_iff_prefix_capacity (Greedy.valid p)).2 hp
    choose car hc using fills
    have hinj : Function.Injective car := by
      intro a b hab
      have ha := hc a
      rw [hab] at ha
      exact Option.some.inj (ha.symm.trans (hc b))
    apply (exists_parks_iff_all p).2
    intro i
    obtain ⟨s, rfl⟩ := hinj.bijective_of_finite.surjective i
    exact ⟨s, hc s⟩

theorem lucky_iff_greedy {n : ℕ} (p : Fin n → Fin n) (s : Fin n) :
    Lucky p s ↔ (∃ σ, Parks p σ) ∧ ∃ i, p i = s ∧ Greedy.execute p i = some s := by
  constructor
  · rintro ⟨σ, hs, hp⟩
    refine ⟨⟨σ, hs⟩, σ.symm s, hp, ?_⟩
    simpa using congrFun ((Greedy.valid p).deterministic hs.shortRun) (σ.symm s)
  · rintro ⟨⟨σ, hs⟩, i, hp, hm⟩
    have hd := congrFun ((Greedy.valid p).deterministic hs.shortRun) i
    have he : σ i = s := Option.some.inj (hd.symm.trans hm)
    exact ⟨σ, hs, by simpa only [← he, σ.symm_apply_apply] using hp⟩

namespace Shuffle

variable {I A B : Type*} [Fintype I] [DecidableEq I]

/-- Interleave two subwords on specified arrival labels. The order on either
label set is inherited, so each component retains its original arrival order. -/
def join (T : Finset I) (w : (T → A) × (↥(Tᶜ) → B)) (i : I) : A ⊕ B :=
  if h : i ∈ T then Sum.inl (w.1 ⟨i, h⟩)
  else Sum.inr (w.2 ⟨i, mem_compl.mpr h⟩)

private theorem join_injective (T : Finset I) :
    Function.Injective (join (A := A) (B := B) T) := by
  intro w v he
  apply Prod.ext
  · funext i
    simpa [join, i.property] using congrFun he i.val
  · funext i
    have hi := mem_compl.mp i.property
    simpa [join, hi] using congrFun he i.val

private noncomputable def leftPositions (w : I → A ⊕ B) : Finset I := by
  classical
  exact univ.filter (fun i => match w i with | Sum.inl _ => True | Sum.inr _ => False)

private theorem recover (T : Finset I) (w : (T → A) × (↥(Tᶜ) → B)) :
    leftPositions (join T w) = T := by
  classical
  apply Finset.ext
  intro i
  unfold leftPositions
  rw [mem_filter]
  by_cases h : i ∈ T <;> simp [join, h]

/-- Exact shuffle factor for two independently allowed families of subwords,
including families whose membership depends on arrival order. -/
theorem count (n m l r : ℕ) [DecidableEq A] [DecidableEq B]
    (L : (T : Finset (Fin n)) → Finset (T → A))
    (R : (T : Finset (Fin n)) → Finset (↥(Tᶜ) → B))
    (hl : ∀ T ∈ univ.powersetCard m, (L T).card = l)
    (hr : ∀ T ∈ univ.powersetCard m, (R T).card = r) :
    ((univ.powersetCard m).biUnion (fun T =>
      ((L T) ×ˢ (R T)).image (join T))).card = n.choose m * (l*r) := by
  classical
  rw [card_biUnion]
  · calc
      _ = ∑ _T ∈ (univ : Finset (Fin n)).powersetCard m, l*r := by
        apply sum_congr rfl
        intro T hT
        rw [card_image_of_injective _ (join_injective T), card_product, hl T hT, hr T hT]
      _ = _ := by simp [card_powersetCard]
  · intro T _ U _ hne
    apply disjoint_left.mpr
    intro w hT hU
    obtain ⟨p, _, hp⟩ := mem_image.mp hT
    obtain ⟨q, _, hq⟩ := mem_image.mp hU
    exact hne (by simpa only [recover] using congrArg leftPositions (hp.trans hq.symm))

private theorem representation (w : I → A ⊕ B) :
    ∃ (T : Finset I) (u : (T → A) × (↥(Tᶜ) → B)), join T u = w := by
  classical
  let T := leftPositions w
  have left (i : T) : ∃ a, w i = Sum.inl a := by
    cases h : w i.val with
    | inl a => exact ⟨a, rfl⟩
    | inr b =>
      have hi := i.property
      simp [T, leftPositions, h] at hi
  have right (i : ↥(Tᶜ)) : ∃ b, w i = Sum.inr b := by
    cases h : w i.val with
    | inr b => exact ⟨b, rfl⟩
    | inl a =>
      have hi := mem_compl.mp i.property
      simp [T, leftPositions, h] at hi
  choose f hf using left
  choose g hg using right
  refine ⟨T, (f,g), ?_⟩
  funext i
  by_cases h : i ∈ T
  · simpa only [join, dite_eq_left h] using (hf ⟨i,h⟩).symm
  · simpa only [join, dite_eq_right h] using (hg ⟨i,mem_compl.mpr h⟩).symm

/-- Cardinality of a finite predicate. -/
noncomputable def countWhere {X : Type*} [Fintype X] (P : X → Prop) : ℕ := by
  classical
  exact (univ.filter P).card

theorem countWhere_filter {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :
    countWhere P = (univ.filter P).card := by
  unfold countWhere
  exact congrArg Finset.card (filter_congr_decidable univ P _)

theorem countWhere_congr {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (P : X → Prop) (Q : Y → Prop) (h : ∀ x, P x ↔ Q (e x)) :
    countWhere P = countWhere Q := by
  classical
  unfold countWhere
  apply card_bij' (fun x _ => e x) (fun y _ => e.symm y)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (h x).1 (mem_filter.mp hx).2⟩
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _, (h _).2 (by simpa using (mem_filter.mp hy).2)⟩
  · intro x _
    exact e.symm_apply_apply x
  · intro y _
    exact e.apply_symm_apply y

/-- Count a property of tagged words whose two ordered component subwords
have independent eligibility conditions, then group by left-subword length. -/
theorem by_size {A B : Type*} [Fintype A] [Fintype B] (n : ℕ)
    (P : (Fin n → A ⊕ B) → Prop)
    (L : (T : Finset (Fin n)) → (T → A) → Prop)
    (R : (T : Finset (Fin n)) → (↥(Tᶜ) → B) → Prop)
    (l r : ℕ → ℕ)
    (h : ∀ T u, P (join T u) ↔ L T u.1 ∧ R T u.2)
    (hl : ∀ T, countWhere (L T) = l T.card)
    (hr : ∀ T, countWhere (R T) = r (n-T.card)) :
    countWhere P = ∑ m ∈ range (n+1), n.choose m * (l m * r (n-m)) := by
  classical
  let left (T : Finset (Fin n)) := univ.filter (L T)
  let right (T : Finset (Fin n)) := univ.filter (R T)
  let part (T : Finset (Fin n)) := ((left T) ×ˢ (right T)).image (join T)
  have eq : univ.filter P = univ.biUnion part := by
    apply Finset.ext
    intro w
    constructor
    · intro hw
      obtain ⟨T, u, rfl⟩ := representation w
      have hu := (h T u).1 (mem_filter.mp hw).2
      exact mem_biUnion.mpr ⟨T, mem_univ _, mem_image.mpr ⟨u, mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hu.1⟩, mem_filter.mpr ⟨mem_univ _, hu.2⟩⟩, rfl⟩⟩
    · intro hw
      obtain ⟨T, _, ht⟩ := mem_biUnion.mp hw
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
      have hm := mem_product.mp hu
      exact mem_filter.mpr ⟨mem_univ _, (h T u).2
        ⟨(mem_filter.mp hm.1).2, (mem_filter.mp hm.2).2⟩⟩
  unfold countWhere
  rw [eq, card_biUnion]
  · calc
      _ = ∑ T : Finset (Fin n), l T.card * r (n-T.card) := by
        apply sum_congr rfl
        intro T _
        change (((left T) ×ˢ (right T)).image (join T)).card = _
        rw [card_image_of_injective _ (join_injective T), card_product]
        exact congrArg₂ (· * ·) (hl T) (hr T)
      _ = _ := by
        simpa [nsmul_eq_mul] using (sum_powerset_apply_card
          (fun m => l m * r (n-m)) (x := (univ : Finset (Fin n))))
  · intro T _ U _ hne
    apply disjoint_left.mpr
    intro w hT hU
    obtain ⟨p, _, hp⟩ := mem_image.mp hT
    obtain ⟨q, _, hq⟩ := mem_image.mp hU
    exact hne (by simpa only [recover] using congrArg leftPositions (hp.trans hq.symm))

end Shuffle

namespace StreetSplit

open Shuffle

private theorem count_subtype {I : Type*} [Fintype I] [DecidableEq I] (T : Finset I)
    (P : I → Prop) (Q : T → Prop) (h : ∀ i : T, P i ↔ Q i) (ht : ∀ i, P i → i ∈ T) :
    countWhere P = countWhere Q := by
  classical
  symm
  unfold countWhere
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (h i).2 (mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact Subtype.ext hij
  · intro i hi
    have hp := (mem_filter.mp hi).2
    exact ⟨⟨i, ht i hp⟩, mem_filter.mpr ⟨mem_univ _, (h _).1 hp⟩, rfl⟩

def glued {n j t : ℕ} (T : Finset (Fin n)) (u : (T → Fin j) × (↥(Tᶜ) → Fin t)) :
    Fin n → Fin (j+t) := fun i => finSumFinEquiv (Shuffle.join T u i)

private theorem low_val {n j t : ℕ} (T : Finset (Fin n))
    (u : (T → Fin j) × (↥(Tᶜ) → Fin t)) (i : Fin n) (hi : i ∈ T) :
    (glued T u i).val = (u.1 ⟨i,hi⟩).val := by simp [glued, Shuffle.join, hi]

private theorem high_val {n j t : ℕ} (T : Finset (Fin n))
    (u : (T → Fin j) × (↥(Tᶜ) → Fin t)) (i : Fin n) (hi : i ∉ T) :
    (glued T u i).val = j+(u.2 ⟨i,mem_compl.mpr hi⟩).val := by simp [glued, Shuffle.join, hi]

theorem low_count {n j t : ℕ} (T : Finset (Fin n))
    (u : (T → Fin j) × (↥(Tᶜ) → Fin t)) (v : Fin j) :
    countWhere (fun i => (glued T u i).val ≤ v.val) = countWhere (fun i => u.1 i ≤ v) := by
  apply count_subtype T
  · intro i
    rw [low_val T u i i.property]
    rfl
  · intro i h
    by_contra hi
    rw [high_val T u i hi] at h
    have hv := v.isLt
    omega

theorem high_count {n j t : ℕ} (T : Finset (Fin n))
    (u : (T → Fin j) × (↥(Tᶜ) → Fin t)) (k : ℕ) :
    countWhere (fun i => j+k ≤ (glued T u i).val) = countWhere (fun i => k ≤ (u.2 i).val) := by
  apply count_subtype (Tᶜ)
  · intro i
    rw [high_val T u i (mem_compl.mp i.property)]
    exact Nat.add_le_add_iff_left
  · intro i h
    apply mem_compl.mpr
    intro hi
    rw [low_val T u i hi] at h
    have hu := (u.1 ⟨i,hi⟩).isLt
    omega

private theorem suffix_size (n k : ℕ) : countWhere (fun s : Fin n => k ≤ s.val) = n-k := by
  classical
  rw [countWhere_filter]
  by_cases hk : k < n
  · have he : univ.filter (fun s : Fin n => k ≤ s.val) = Ici ⟨k,hk⟩ := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_Ici, Fin.le_def]
    rw [he, Fin.card_Ici]
  · have he : univ.filter (fun s : Fin n => k ≤ s.val) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact hk ((mem_filter.mp hs).2.trans_lt s.isLt)
    rw [he, card_empty]
    omega

private theorem low_high {n j : ℕ} (p : Fin n → Fin j) (k : ℕ) :
    countWhere (fun i => (p i).val ≤ k) + countWhere (fun i => k+1 ≤ (p i).val) = n := by
  classical
  rw [countWhere_filter, countWhere_filter]
  simpa [Nat.succ_le_iff] using
    (card_filter_add_card_filter_not (s := univ) (fun i => (p i).val ≤ k))

end StreetSplit

namespace Circle

/-- Remaining circle positions, written as offsets from the arriving car's preference. -/
def offsets {t : ℕ} (p : Fin (t+1)) (free : Finset (Fin (t+1))) :=
  free.image (fun x => x-p)

def shift {t : ℕ} (a : Fin (t+1)) (free : Finset (Fin (t+1))) :=
  free.image (fun x => x+a)

/-- Remove the first free position in clockwise order beginning at p. -/
def park {t : ℕ} (p : Fin (t+1)) (free : Finset (Fin (t+1))) :=
  let F := offsets p free
  if h : F.Nonempty then shift p (F.erase (F.min' h)) else ∅

private theorem offsets_card {t : ℕ} (p : Fin (t+1)) (free : Finset (Fin (t+1))) :
    (offsets p free).card = free.card :=
  card_image_of_injective _ (fun _ _ he => sub_left_inj.mp he)

private theorem shift_card {t : ℕ} (p : Fin (t+1)) (free : Finset (Fin (t+1))) :
    (shift p free).card = free.card :=
  card_image_of_injective _ (fun _ _ he => add_right_cancel he)

theorem park_card {t : ℕ} (p : Fin (t+1)) (free : Finset (Fin (t+1))) :
    (park p free).card = free.card-1 := by
  unfold park
  dsimp only
  split
  next h =>
    rw [shift_card, card_erase_of_mem (min'_mem _ h), offsets_card]
  next h =>
    have hzero := Finset.not_nonempty_iff_eq_empty.mp h
    have hc := offsets_card p free
    rw [hzero, card_empty] at hc
    simp [← hc]

private theorem offsets_shift {t : ℕ} (p a : Fin (t+1)) (free : Finset (Fin (t+1))) :
    offsets (p+a) (shift a free) = offsets p free := by
  unfold offsets shift
  rw [image_image]
  apply image_congr
  intro x _
  dsimp only [Function.comp_apply]
  abel

theorem park_shift {t : ℕ} (p a : Fin (t+1)) (free : Finset (Fin (t+1))) :
    park (p+a) (shift a free) = shift a (park p free) := by
  simp only [park, offsets_shift]
  split
  · unfold shift
    rw [image_image]
    apply image_congr
    intro x _
    exact (add_assoc _ _ _).symm
  · simp [shift]

def run {t : ℕ} (free : Finset (Fin (t+1))) :
    List (Fin (t+1)) → Finset (Fin (t+1))
  | [] => free
  | p :: ps => run (park p free) ps

private theorem run_shift {t : ℕ} (a : Fin (t+1)) (ps : List (Fin (t+1)))
    (free : Finset (Fin (t+1))) :
    run (shift a free) (ps.map (fun p => p+a)) = shift a (run free ps) := by
  induction ps generalizing free with
  | nil => rfl
  | cons p ps ih => simpa only [List.map_cons, run, park_shift] using ih (park p free)

private theorem run_card {t : ℕ} (ps : List (Fin (t+1))) (free : Finset (Fin (t+1))) :
    (run free ps).card = free.card-ps.length := by
  induction ps generalizing free with
  | nil => simp [run]
  | cons p ps ih =>
    rw [run, ih, park_card, List.length_cons]
    omega

def holes {t m : ℕ} (w : Fin m → Fin (t+1)) : Finset (Fin (t+1)) :=
  run univ (List.ofFn w)

theorem holes_card {t m : ℕ} (w : Fin m → Fin (t+1)) :
    (holes w).card = t+1-m := by simp [holes, run_card]

theorem holes_shift {t m : ℕ} (w : Fin m → Fin (t+1)) (a : Fin (t+1)) :
    holes (fun i => w i+a) = shift a (holes w) := by
  have hu : shift a univ = univ := by
    apply eq_univ_iff_forall.mpr
    intro b
    exact mem_image.mpr ⟨b-a, mem_univ _, sub_add_cancel _ _⟩
  have hh := run_shift a (List.ofFn w) univ
  rw [hu, List.map_ofFn] at hh
  exact hh

def emptyWords {t : ℕ} (m : ℕ) (a : Fin (t+1)) : Finset (Fin m → Fin (t+1)) :=
  univ.filter (fun w => a ∈ holes w)

private theorem at_shift {t m : ℕ} (w : Fin m → Fin (t+1)) (a b : Fin (t+1)) :
    b+a ∈ holes (fun i => w i+a) ↔ b ∈ holes w := by
  rw [holes_shift]
  simp [shift]

theorem emptyWords_equipotent {t : ℕ} (m : ℕ) (a b : Fin (t+1)) :
    (emptyWords m a).card = (emptyWords m b).card := by
  let z := b-a
  have hab : a+z = b := by dsimp [z]; abel
  have hba : b+(-z) = a := by dsimp [z]; abel
  apply card_bij' (fun w _ i => w i+z) (fun w _ i => w i+(-z))
  · intro w hw
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [← hab]
    exact (at_shift w z a).2 (mem_filter.mp hw).2
  · intro w hw
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [← hba]
    exact (at_shift w (-z) b).2 (mem_filter.mp hw).2
  · intro w _
    funext i
    simp
  · intro w _
    funext i
    simp

/-- Pollak's marked-hole double count on a circle with t+1 spots. -/
theorem marked_hole_count (t m : ℕ) (a : Fin (t+1)) :
    (t+1) * (emptyWords m a).card = (t+1)^m * (t+1-m) := by
  calc
    _ = ∑ b : Fin (t+1), (emptyWords m b).card := by
      simp_rw [emptyWords_equipotent m _ a]
      simp
    _ = ∑ w : Fin m → Fin (t+1), (holes w).card := by
      simp only [emptyWords, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      rw [← sum_filter]
      simp
    _ = _ := by simp [holes_card]

/-- The first available position in linear order, with the last spot used as a
sentinel for overflow. -/
def linearPark {t : ℕ} (p : Fin (t+1)) (free : Finset (Fin (t+1))) :=
  let F := free.filter (fun s => p ≤ s)
  if h : F.Nonempty then free.erase (F.min' h) else free

private theorem offsets_back {t : ℕ} (p : Fin (t+1)) (free : Finset (Fin (t+1))) :
    shift p (offsets p free) = free := by
  simp [shift, offsets, image_image, Function.comp_def]

private theorem park_erase {t : ℕ} (p : Fin (t+1)) (free : Finset (Fin (t+1)))
    (h : (offsets p free).Nonempty) :
    park p free = free.erase ((offsets p free).min' h + p) := by
  rw [park, dite_eq_left h]
  change ((offsets p free).erase _).image (fun x => x+p) = _
  rw [image_erase (fun _ _ he => add_right_cancel he)]
  change (shift p (offsets p free)).erase _ = _
  rw [offsets_back]

theorem park_subset {t : ℕ} (p : Fin (t+1)) (free : Finset (Fin (t+1))) :
    park p free ⊆ free := by
  by_cases h : (offsets p free).Nonempty
  · rw [park_erase _ _ h]
    exact erase_subset _ _
  · simp [park, h]

private theorem linearPark_subset {t : ℕ} (p : Fin (t+1)) (free : Finset (Fin (t+1))) :
    linearPark p free ⊆ free := by
  unfold linearPark
  dsimp only
  split
  · exact erase_subset _ _
  · exact Subset.rfl

/-- Cutting the circle at the vacant sentinel preserves the next arrival's
destination, including the case where that car reaches the sentinel. -/
theorem park_eq_linear {t : ℕ} (p : Fin (t+1)) (free : Finset (Fin (t+1)))
    (hmark : Fin.last t ∈ free) : park p free = linearPark p free := by
  let F := offsets p free
  have hm : Fin.last t - p ∈ F := mem_image.mpr ⟨_, hmark, rfl⟩
  have hF : F.Nonempty := ⟨_, hm⟩
  obtain ⟨s, hs, he⟩ := mem_image.mp (show F.min' hF ∈ offsets p free from min'_mem F hF)
  have hL := F.min'_le _ hm
  rw [← he] at hL
  have hps : p ≤ s := by
    by_contra! hlt
    change (s-p).val ≤ (Fin.last t-p).val at hL
    rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.sub_val_of_le (Fin.le_last p), Fin.val_last] at hL
    have hp := p.isLt
    omega
  let G := free.filter (fun s => p ≤ s)
  have hsG : s ∈ G := mem_filter.mpr ⟨hs, hps⟩
  have hG : G.Nonempty := ⟨s, hsG⟩
  have hmin : G.min' hG = s := by
    apply le_antisymm (G.min'_le s hsG)
    have hmG := mem_filter.mp (show G.min' hG ∈ G from min'_mem G hG)
    have hmem : G.min' hG-p ∈ F := mem_image.mpr ⟨_, hmG.1, rfl⟩
    have hle := F.min'_le _ hmem
    rw [← he] at hle
    change (s-p).val ≤ (G.min' hG-p).val at hle
    rw [Fin.sub_val_of_le hps, Fin.sub_val_of_le hmG.2] at hle
    change s.val ≤ (G.min' hG).val
    have hp₁ : p.val ≤ s.val := hps
    have hp₂ : p.val ≤ (G.min' hG).val := hmG.2
    omega
  rw [park_erase _ _ hF]
  change free.erase (F.min' hF+p) = _
  rw [← he, sub_add_cancel]
  change _ = if h : G.Nonempty then free.erase (G.min' h) else free
  rw [dite_eq_left hG, hmin]

def linearRun {t : ℕ} (free : Finset (Fin (t+1))) :
    List (Fin (t+1)) → Finset (Fin (t+1))
  | [] => free
  | p :: ps => linearRun (linearPark p free) ps

private theorem run_subset {t : ℕ} (ps : List (Fin (t+1))) (free : Finset (Fin (t+1))) :
    run free ps ⊆ free := by
  induction ps generalizing free with
  | nil => exact Subset.rfl
  | cons p ps ih => exact (ih _).trans (park_subset p free)

private theorem linearRun_subset {t : ℕ} (ps : List (Fin (t+1))) (free : Finset (Fin (t+1))) :
    linearRun free ps ⊆ free := by
  induction ps generalizing free with
  | nil => exact Subset.rfl
  | cons p ps ih => exact (ih _).trans (linearPark_subset p free)

/-- A word leaves the sentinel vacant on the circle exactly when ordinary
linear parking leaves it vacant. -/
theorem cut_circle {t : ℕ} (ps : List (Fin (t+1))) (free : Finset (Fin (t+1))) :
    Fin.last t ∈ run free ps ↔ Fin.last t ∈ linearRun free ps := by
  induction ps generalizing free with
  | nil => rfl
  | cons p ps ih =>
    by_cases hm : Fin.last t ∈ free
    · simpa only [run, linearRun, park_eq_linear p free hm] using ih (linearPark p free)
    · exact ⟨fun h => (hm (run_subset _ free h)).elim,
        fun h => (hm (linearRun_subset _ free h)).elim⟩

private theorem pref_ne_sentinel {t : ℕ} (ps : List (Fin (t+1))) (free : Finset (Fin (t+1)))
    (hv : Fin.last t ∈ linearRun free ps) : ∀ p ∈ ps, p ≠ Fin.last t := by
  induction ps generalizing free with
  | nil => simp
  | cons p ps ih =>
    have hm := linearRun_subset ps (linearPark p free) hv
    have hp : p ≠ Fin.last t := by
      rintro rfl
      have h0 := linearPark_subset (Fin.last t) free hm
      have eq : free.filter (fun s => Fin.last t ≤ s) = {Fin.last t} := by
        ext s
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨_, h⟩
          exact le_antisymm (Fin.le_last s) h
        · rintro rfl
          exact ⟨h0, le_rfl⟩
      unfold linearPark at hm
      dsimp only at hm
      rw [eq] at hm
      simp at hm
    exact fun x hx => (List.mem_cons.mp hx).elim (fun he => by simpa only [he] using hp) (ih _ hv x)

def linearWords (t m : ℕ) : Finset (Fin m → Fin t) :=
  univ.filter (fun w => Fin.last t ∈ linearRun univ (List.ofFn (fun i => (w i).castSucc)))

/-- Number of successful words of m cars on t linear spots, in integer form
valid also for the empty word and for overflow. -/
theorem linear_word_count (t m : ℕ) :
    (t+1) * (linearWords t m).card = (t+1)^m * (t+1-m) := by
  have cut : (linearWords t m).card = (emptyWords m (Fin.last t)).card := by
    apply card_bij (fun w _ i => (w i).castSucc)
    · intro w hw
      apply mem_filter.mpr
      exact ⟨mem_univ _, (cut_circle _ _).2 (mem_filter.mp hw).2⟩
    · intro w _ v _ he
      funext i
      exact Fin.castSucc_inj.mp (congrFun he i)
    · intro w hw
      have hm := (cut_circle _ _).1 (mem_filter.mp hw).2
      have hn (i : Fin m) : (w i).val < t := by
        have hn := pref_ne_sentinel (List.ofFn w) univ hm (w i)
          (List.mem_ofFn.mpr ⟨i, rfl⟩)
        have hlt := (w i).isLt
        have hne : (w i).val ≠ t := fun he => hn (Fin.ext he)
        omega
      let v (i : Fin m) : Fin t := ⟨(w i).val, hn i⟩
      have he : (fun i => (v i).castSucc) = w := by funext i; exact Fin.ext rfl
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, by simpa only [he] using hm⟩, he⟩
  rw [cut]
  exact marked_hole_count t m _

/-- Pollak's usual square-street formula for the linear parking algorithm. -/
theorem square_count (n : ℕ) : (linearWords n n).card = (n+1)^(n-1) := by
  cases n with
  | zero => simpa using linear_word_count 0 0
  | succ k =>
    have h := linear_word_count (k+1) (k+1)
    rw [show k+1+1-(k+1) = 1 by omega, mul_one, pow_succ, Nat.mul_comm _ (k+1+1)] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h

end Circle

namespace Circle

private def freeBefore {m u : ℕ} (out : Fin m → Option (Fin u)) (k : ℕ) :
    Finset (Fin u) := univ.filter fun s => ∀ i : Fin m, i.val < k → out i ≠ some s

private theorem mem_freeBefore {m u k : ℕ} (out : Fin m → Option (Fin u)) (s : Fin u) :
    s ∈ freeBefore out k ↔ ∀ i : Fin m, i.val < k → out i ≠ some s := by
  simp [freeBefore]

private theorem before_step {m t : ℕ} {p : Fin m → Fin (t+1)}
    {out : Fin m → Option (Fin (t+1))} (run : ShortRun p out) (i : Fin m) :
    linearPark (p i) (freeBefore out i.val) = freeBefore out (i.val+1) := by
  classical
  let F := freeBefore out i.val
  let E := F.filter (fun v => p i ≤ v)
  have next (z : Fin (t+1)) :
      z ∈ freeBefore out (i.val+1) ↔ z ∈ F ∧ out i ≠ some z := by
    rw [mem_freeBefore]
    constructor
    · intro h
      exact ⟨(mem_freeBefore out z).2 (fun k hk => h k (by omega)), h i (by omega)⟩
    · rintro ⟨hf, hi⟩ k hk
      by_cases he : k = i
      · simpa [he] using hi
      · exact (mem_freeBefore out z).1 hf k (by
          have ne : k.val ≠ i.val := fun h => he (Fin.ext h)
          omega)
  change (if h : E.Nonempty then F.erase (E.min' h) else F) = _
  cases ho : out i with
  | none =>
    have empty : ¬ E.Nonempty := by
      rintro ⟨z,hz⟩
      obtain ⟨hf,hp⟩ := mem_filter.mp hz
      obtain ⟨k,hk,he⟩ := run.overflow i ho z hp
      exact (mem_freeBefore out z).1 hf k hk he
    rw [dite_eq_right empty]
    ext z
    rw [next, ho]
    simp
  | some s =>
    have hs : s ∈ E := mem_filter.mpr ⟨(mem_freeBefore out s).2 (by
      intro k hk he
      exact hk.ne (congrArg Fin.val (run.unique k i s he ho))), run.forward i s ho⟩
    have ne : E.Nonempty := ⟨s,hs⟩
    have small : E.min' ne = s := by
      apply le_antisymm (E.min'_le _ hs)
      by_contra! hlt
      obtain ⟨hf,hp⟩ := mem_filter.mp (E.min'_mem ne)
      obtain ⟨k,hk,he⟩ := run.skipped i s ho _ hp hlt
      exact (mem_freeBefore out _).1 hf k hk he
    rw [dite_eq_left ne, small]
    ext z
    rw [mem_erase, next, ho]
    simp [and_comm, eq_comm]

private theorem linearRun_append {t : ℕ} (xs ys : List (Fin (t+1)))
    (F : Finset (Fin (t+1))) :
    linearRun F (xs ++ ys) = linearRun (linearRun F xs) ys := by
  induction xs generalizing F with
  | nil => rfl
  | cons a xs ih => exact ih (linearPark a F)

/-- The free positions in the list algorithm are exactly the unoccupied
positions of any valid short-street transcript on the same preferences. -/
theorem linearRun_free_iff {m t : ℕ} {p : Fin m → Fin (t+1)}
    {out : Fin m → Option (Fin (t+1))} (run : ShortRun p out) (s : Fin (t+1)) :
    s ∈ linearRun univ (List.ofFn p) ↔ ∀ i, out i ≠ some s := by
  classical
  have pref (k : ℕ) (hk : k ≤ m) :
      linearRun univ ((List.ofFn p).take k) = freeBefore out k := by
    induction k with
    | zero => simp [linearRun, freeBefore]
    | succ k ih =>
      have hkm : k < m := by omega
      rw [List.take_succ_eq_append_getElem (l := List.ofFn p) (i := k)
          (by simpa using hkm), linearRun_append,
        ih (by omega)]
      simpa [linearRun] using before_step run (⟨k,hkm⟩ : Fin m)
  have hfull : linearRun univ (List.ofFn p) = freeBefore out m := by
    have he := pref m le_rfl
    rwa [List.take_of_length_le (by simp : (List.ofFn p).length ≤ m)] at he
  rw [hfull, mem_freeBefore]
  exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

private def clip {t : ℕ} (o : Option (Fin (t+1))) : Option (Fin t) :=
  o.bind (Fin.lastCases none some)

private theorem clip_some {t : ℕ} (o : Option (Fin (t+1))) (s : Fin t) :
    clip o = some s ↔ o = some s.castSucc := by
  cases o with
  | none => simp [clip]
  | some v =>
    refine Fin.lastCases ?_ (fun y => ?_) v
    · simp [clip, (Fin.castSucc_lt_last s).ne.symm]
    · simp [clip]

private theorem clip_run {m t : ℕ} (p : Fin m → Fin t)
    {out : Fin m → Option (Fin (t+1))} (h : ShortRun (fun i => (p i).castSucc) out) :
    ShortRun p (fun i => clip (out i)) where
  unique i k s hi hk := h.unique i k s.castSucc ((clip_some _ _).1 hi) ((clip_some _ _).1 hk)
  forward i s hi := h.forward i s.castSucc ((clip_some _ _).1 hi)
  skipped i s hi v hp hv := by
    obtain ⟨k,hk,he⟩ := h.skipped i s.castSucc ((clip_some _ _).1 hi) v.castSucc hp hv
    exact ⟨k,hk,(clip_some _ _).2 he⟩
  overflow i hi v hp := by
    have convert (prev : ∃ k < i, out k = some v.castSucc) :
        ∃ k < i, clip (out k) = some v := by
      obtain ⟨k,hk,he⟩ := prev
      exact ⟨k,hk,(clip_some _ _).2 he⟩
    cases ho : out i with
    | none => exact convert (h.overflow i ho _ hp)
    | some s =>
      have hs : s = Fin.last t := by
        by_contra hn
        obtain ⟨z,hz⟩ := Fin.exists_castSucc_eq.mpr hn
        have he := (clip_some (out i) z).2 (by simpa [hz] using ho)
        simp [hi] at he
      subst s
      exact convert (h.skipped i _ ho _ hp (Fin.castSucc_lt_last v))

/-- Pollak's marked-hole word condition is equivalent to every car parking
in the canonical greedy run on the original street. -/
theorem mem_linearWords_iff {m t : ℕ} (w : Fin m → Fin t) :
    w ∈ linearWords t m ↔ ∀ i, ∃ s, Greedy.execute w i = some s := by
  classical
  let p := fun i : Fin m => (w i).castSucc
  let out := Greedy.execute p
  have h : ShortRun p out := Greedy.valid p
  have eq : (fun i => clip (out i)) = Greedy.execute w :=
    (clip_run w h).deterministic (Greedy.valid w)
  change w ∈ univ.filter _ ↔ _
  rw [mem_filter]
  simp only [mem_univ, true_and]
  rw [linearRun_free_iff h, ← eq]
  constructor
  · intro vacant i
    cases ho : out i with
    | none =>
      obtain ⟨k,_,hk⟩ := h.overflow i ho (Fin.last t) (Fin.le_last _)
      exact (vacant k hk).elim
    | some v =>
      have hn : v ≠ Fin.last t := fun he => vacant i (ho.trans (congrArg some he))
      obtain ⟨s,hs⟩ := Fin.exists_castSucc_eq.mpr hn
      exact ⟨s,(clip_some _ s).2 (by simpa [hs] using ho)⟩
  · intro allPark i he
    obtain ⟨s,hs⟩ := allPark i
    have bad := ((clip_some _ _).1 hs).symm.trans he
    exact (Fin.castSucc_lt_last s).ne (Option.some.inj bad)

theorem greedy_word_count (t m : ℕ) :
    (t+1) * (univ.filter (fun w : Fin m → Fin t =>
      ∀ i, ∃ s, Greedy.execute w i = some s)).card = (t+1)^m * (t+1-m) := by
  classical
  have he : (univ.filter (fun w : Fin m → Fin t =>
      ∀ i, ∃ s, Greedy.execute w i = some s)) = linearWords t m := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_linearWords_iff]
  rw [he]
  exact linear_word_count t m

end Circle

/-- Leading coefficient of the summand with first hole at position k + 1. -/
def weight (d k : ℕ) : ℚ :=
  ((k : ℚ) + 1)^k * ((↑(d-k) : ℚ) + 1)^(d-k) /
  (2 * ((d : ℚ) + 2) * k.factorial * (d-k).factorial)

theorem weight_pos (d k : ℕ) : 0 < weight d k := by
  unfold weight
  positivity

noncomputable def basis (d k : ℕ) : ℚ[X] :=
  descPochhammer ℚ k *
    (descPochhammer ℚ (d-k)).comp (X - C ((k : ℚ) + 1))

private theorem basis_monic (d k : ℕ) : (basis d k).Monic :=
  (monic_descPochhammer ℚ k).mul ((monic_descPochhammer ℚ (d-k)).comp_X_sub_C _)

private theorem basis_degree (d k : ℕ) (hk : k ≤ d) : (basis d k).natDegree = d := by
  rw [basis, natDegree_mul (monic_descPochhammer ℚ k).ne_zero
    ((monic_descPochhammer ℚ (d-k)).comp_X_sub_C _).ne_zero,
    natDegree_comp, natDegree_X_sub_C, mul_one, descPochhammer_natDegree,
    descPochhammer_natDegree]
  omega

noncomputable def correction (d : ℕ) : ℚ[X] :=
  ∑ k ∈ range (d+1), C (weight d k) * basis d k

def leading (d : ℕ) : ℚ := ∑ k ∈ range (d+1), weight d k

theorem leading_pos (d : ℕ) : 0 < leading d :=
  sum_pos (fun k _ => weight_pos d k) ⟨0, mem_range.mpr (by omega)⟩

theorem correction_coeff (d : ℕ) : (correction d).coeff d = leading d := by
  unfold correction leading
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro k hk
  rw [coeff_C_mul, show (basis d k).coeff d = 1 from by
    simpa only [leadingCoeff, basis_degree d k (by simpa using mem_range.mp hk)] using
      (basis_monic d k).leadingCoeff, mul_one]

theorem correction_degree (d : ℕ) : (correction d).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    rw [natDegree_C_mul (weight_pos d k).ne', basis_degree d k (by simpa using mem_range.mp hk)]
  · rw [correction_coeff]
    exact (leading_pos d).ne'

/-- Evaluation at a street length produces the first-hole binomial sum. -/
theorem correction_eval (d n : ℕ) (hn : d+2 ≤ n) :
    (correction d).eval (n : ℚ) =
    ∑ k ∈ range (d+1), ((k : ℚ)+1)^k * ((↑(d-k) : ℚ)+1)^(d-k) *
      n.choose k * (n-(k+1)).choose (d-k) / (2 * ((d : ℚ)+2)) := by
  unfold correction
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro k hk
  have hkn : k + 1 ≤ n := by have := mem_range.mp hk; omega
  simp only [basis, eval_mul, eval_C, eval_comp, eval_sub, eval_X]
  rw [Nat.cast_choose_eq_descPochhammer_div, Nat.cast_choose_eq_descPochhammer_div,
    Nat.cast_sub hkn, Nat.cast_add, Nat.cast_one]
  unfold weight
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The exact lucky-word count at one-based spot j = d + 2, for every n ≥ j. -/
def LuckyCountIdentity (d : ℕ) : Prop :=
  ∀ (n : ℕ) (hn : d+2 ≤ n),
    (luckyCount n ⟨d+1, by omega⟩ : ℚ) =
      ((d : ℚ)+3) / (2*((d : ℚ)+2)) * ((n : ℚ)+1)^(n-1) -
      (correction d).eval (n : ℚ) * (↑(n-(d+2)+1) : ℚ)^(n-(d+2)+1)

/-- The unconditional lucky rate on the truncated street: the number of cars
before its final spot is occupied ranges from zero through j-1. -/
theorem mean_last_rate (j : ℕ) (hj : 0 < j) :
    (∑ s ∈ range j, ((j : ℚ) - s) / (j : ℚ)^2) =
      ((j : ℚ)+1)/(2*(j : ℚ)) := by
  have hsum (m : ℕ) : 2 * (∑ i ∈ range m, (i : ℚ)) = (m : ℚ)*((m : ℚ)-1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, Nat.cast_succ]
      nlinarith only [ih]
  rw [← sum_div, sum_sub_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul]
  have h : (∑ i ∈ range j, (i : ℚ)) = (j : ℚ)*((j : ℚ)-1)/2 := by
    linarith only [hsum j]
  rw [h]
  have hj' : (j : ℚ) ≠ 0 := by positivity
  field_simp
  ring

/-- Subtracting words with a first hole from both unrestricted counts
expresses the full-street deficiency as a sum of hole-class deficiencies. -/
theorem first_hole_subtraction {ι : Type*} (I : Finset ι)
    (full lucky total α : ℚ) (holes rate : ι → ℚ)
    (hall : full + ∑ i ∈ I, holes i = total)
    (hlucky : lucky + ∑ i ∈ I, rate i * holes i = α * total) :
    α * full - lucky = ∑ i ∈ I, (rate i - α) * holes i := by
  simp_rw [sub_mul]
  rw [sum_sub_distrib, ← mul_sum]
  rw [← hall, mul_add] at hlucky
  linarith

/-- Integer binomial telescope after clearing the terminal factor r. -/
theorem binomial_telescope (q r : ℕ) (hr : 0 < r) :
    ∑ i ∈ range r, (i+1) * (q+r).choose (q+i+1) *
      q^(q+i+1) * r^(r-i-1) =
    (q+r-1).choose q * q^(q+1) * r^r := by
  let b (i : ℕ) := (q+r-1).choose (q+i) * q^(q+i+1) * r^(r-i)
  have step (i : ℕ) (hi : i < r) :
      (i+1) * (q+r).choose (q+i+1) * q^(q+i+1) * r^(r-i-1) + b (i+1) = b i := by
    have hN : q+r-1+1 = q+r := by omega
    have hA := Nat.add_one_mul_choose_eq (q+r-1) (q+i)
    rw [hN] at hA
    have hP := Nat.choose_succ_succ' (q+r-1) (q+i)
    rw [hN] at hP
    have hc : (i+1) * (q+r).choose (q+i+1) + q * (q+r-1).choose (q+i+1) =
        r * (q+r-1).choose (q+i) := by
      rw [hP] at hA ⊢
      nlinarith only [hA]
    have hrpow : r-i = r-i-1+1 := by omega
    have hrt : r-(i+1) = r-i-1 := by omega
    unfold b
    rw [hrt, show q+(i+1) = q+i+1 by omega, pow_succ q (q+i+1)]
    conv_rhs => rw [hrpow, pow_succ]
    calc
      _ = ((i+1) * (q+r).choose (q+i+1) + q * (q+r-1).choose (q+i+1)) *
        q^(q+i+1) * r^(r-i-1) := by ring
      _ = _ := by rw [hc]; ring
  have telescoped (k : ℕ) (hk : k ≤ r) :
      (∑ i ∈ range k, (i+1) * (q+r).choose (q+i+1) *
        q^(q+i+1) * r^(r-i-1)) + b k = b 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_assoc, step k (by omega)]
      exact ih (by omega)
  have hb : b r = 0 := by
    simp [b, Nat.choose_eq_zero_of_lt (show q+r-1 < q+r by omega)]
  have ht := telescoped r le_rfl
  rw [hb, add_zero] at ht
  simpa [b] using ht

/-- Shift the terminal binomial by one, giving the binomial that appears
in the correction polynomial. Here the right side of a hole has u+1 spots. -/
theorem hole_kernel (u r : ℕ) (hr : 0 < r) :
    ∑ i ∈ range r, (i+1) * (u+1+r).choose (u+1+i+1) *
      (u+1)^(u+1+i+1) * r^(r-i-1) =
    (u+r).choose u * (u+1)^(u+1) * r^(r+1) := by
  rw [binomial_telescope (u+1) r hr, show u+1+r-1 = u+r by omega, pow_succ (u+1) (u+1),
    pow_succ r r]
  have hh := Nat.choose_succ_right_eq (u+r) u
  rw [show u+r-u = r by omega] at hh
  calc
    _ = ((u+r).choose (u+1) * (u+1)) * (u+1)^(u+1) * r^r := by ring
    _ = _ := by rw [hh]; ring

/-- The short street fills, with additional cars allowed to pass its end. -/
def Fills {A S : Type*} [LinearOrder A] [WellFoundedLT A] [LinearOrder S] [Fintype S]
    (p : A → S) : Prop := ∀ s, ∃ i, Greedy.execute p i = some s

/-- Every car parks in the short street. -/
def AllPark {A S : Type*} [LinearOrder A] [WellFoundedLT A] [LinearOrder S] [Fintype S]
    (p : A → S) : Prop := ∀ i, ∃ s, Greedy.execute p i = some s

/-- The marked spot is taken by a car preferring it, allowing overflow elsewhere. -/
def EndpointLucky {A S : Type*} [LinearOrder A] [WellFoundedLT A] [LinearOrder S] [Fintype S]
    (p : A → S) (s : S) : Prop := ∃ i, p i = s ∧ Greedy.execute p i = some s

noncomputable def prefixFull (j m : ℕ) : ℕ := by
  classical
  exact (univ.filter (fun p : Fin m → Fin j => Fills p)).card

/-- The street length is b+1, and the marked spot is its last (zero-based b). -/
noncomputable def prefixLucky (b m : ℕ) : ℕ := by
  classical
  exact (univ.filter (fun p : Fin m → Fin (b+1) =>
    Fills p ∧ EndpointLucky p (Fin.last b))).card

noncomputable def prefixEndpoint (b m : ℕ) : ℕ := by
  classical
  exact (univ.filter (fun p : Fin m → Fin (b+1) => EndpointLucky p (Fin.last b))).card

namespace StreetSplit

open Shuffle

/-- The two independent eligibility tests for the full-street interleaving. -/
theorem success_glued {j t : ℕ} (T : Finset (Fin (j+t)))
    (u : (T → Fin j) × (↥(Tᶜ) → Fin t)) :
    (∃ σ, Parks (glued T u) σ) ↔ Fills u.1 ∧ AllPark u.2 := by
  classical
  constructor
  · intro hs
    constructor
    · apply (fills_iff_prefix_capacity (Greedy.valid u.1)).2
      intro v
      have hh := (success_iff_prefix _).1 hs (v.castAdd t)
      simp only [← countWhere_filter] at hh ⊢
      change v.val+1 ≤ countWhere (fun i => (glued T u i).val ≤ v.val) at hh
      rw [low_count] at hh
      exact hh
    · apply (parks_iff_suffix_capacity (Greedy.valid u.2)).2
      intro k
      have hh := (parks_iff_suffix_capacity (Greedy.valid (glued T u))).1
        ((exists_parks_iff_all _).1 hs) (j+k)
      simp only [← countWhere_filter] at hh ⊢
      change countWhere (fun i => j+k ≤ (glued T u i).val) ≤
        countWhere (fun s : Fin (j+t) => j+k ≤ s.val) at hh
      rw [high_count, suffix_size] at hh
      change countWhere (fun i => k ≤ (u.2 i).val) ≤ countWhere (fun s : Fin t => k ≤ s.val)
      rw [suffix_size]
      omega
  · rintro ⟨hl, hr⟩
    apply (success_iff_prefix _).2
    intro v
    simp only [← countWhere_filter]
    change v.val+1 ≤ countWhere (fun i => (glued T u i).val ≤ v.val)
    by_cases hv : v.val < j
    · rw [low_count T u ⟨v.val,hv⟩]
      simpa only [← countWhere_filter] using
        (fills_iff_prefix_capacity (Greedy.valid u.1)).1 hl ⟨v.val,hv⟩
    · let k := v.val+1-j
      have hj : j+k = v.val+1 := by dsimp [k]; omega
      have hh := (parks_iff_suffix_capacity (Greedy.valid u.2)).1 hr k
      simp only [← countWhere_filter] at hh
      change countWhere (fun i => k ≤ (u.2 i).val) ≤ countWhere (fun s : Fin t => k ≤ s.val) at hh
      rw [← high_count T u k, hj, suffix_size] at hh
      have ht := low_high (glued T u) v.val
      have hv' := v.isLt
      dsimp [k] at hh
      omega

def clip {j t : ℕ} (s : Fin (j+t)) : Option (Fin j) :=
  if h : s.val < j then some ⟨s.val,h⟩ else none

private theorem clip_some {j t : ℕ} (s : Fin (j+t)) (v : Fin j) :
    clip s = some v ↔ s.val = v.val := by
  constructor
  · intro h
    unfold clip at h
    split at h
    · exact congrArg Fin.val (Option.some.inj h)
    · contradiction
  · intro h
    have hl : s.val < j := by rw [h]; exact v.isLt
    simp only [clip, dite_eq_left hl, Option.some.injEq]
    exact Fin.ext h

private theorem lower_label {j t : ℕ} {T : Finset (Fin (j+t))}
    {u : (T → Fin j) × (↥(Tᶜ) → Fin t)} {i : Fin (j+t)} (h : (glued T u i).val < j) : i ∈ T := by
  by_contra hi
  rw [high_val T u i hi] at h
  omega

/-- A successful outcome induces precisely the discard-on-overflow run of
the left subword, so the identity of a lucky left spot is preserved. -/
theorem left_run {j t : ℕ} (T : Finset (Fin (j+t)))
    (u : (T → Fin j) × (↥(Tᶜ) → Fin t)) {σ : Equiv.Perm (Fin (j+t))}
    (hs : Parks (glued T u) σ) : ShortRun u.1 (fun i => clip (σ i.val)) := by
  have prior (i : T) (v : Fin j) (hp : u.1 i ≤ v) (hv : v.val < (σ i.val).val) :
      ∃ k < i, clip (σ k.val) = some v := by
    have hp' : glued T u i ≤ v.castAdd t := by
      change (glued T u i).val ≤ v.val
      rw [low_val T u i i.property]
      exact hp
    obtain ⟨k, hk, he⟩ := (hs i.val).2 (v.castAdd t) hp' hv
    have hpk : (glued T u k).val ≤ (σ k).val := (hs k).1
    rw [he, Fin.val_castAdd] at hpk
    exact ⟨⟨k,lower_label (hpk.trans_lt v.isLt)⟩, hk, (clip_some _ _).2
      (congrArg Fin.val he)⟩
  constructor
  · intro i k v hi hk
    exact Subtype.ext (σ.injective (Fin.ext
      (((clip_some _ _).1 hi).trans ((clip_some _ _).1 hk).symm)))
  · intro i s ho
    have hp : (glued T u i).val ≤ (σ i.val).val := (hs i.val).1
    rw [low_val T u i i.property, (clip_some _ _).1 ho] at hp
    exact hp
  · intro i s ho v hp hv
    apply prior i v hp
    rw [(clip_some _ _).1 ho]
    exact hv
  · intro i ho v hp
    apply prior i v hp
    by_contra! hh
    have hlt := hh.trans_lt v.isLt
    simp [clip, hlt] at ho

theorem lucky_glued {j t : ℕ} (T : Finset (Fin (j+t)))
    (u : (T → Fin j) × (↥(Tᶜ) → Fin t)) (s : Fin j) :
    Lucky (glued T u) (s.castAdd t) ↔ (Fills u.1 ∧ EndpointLucky u.1 s) ∧ AllPark u.2 := by
  constructor
  · rintro ⟨σ, hs, hp⟩
    have hsplit := (success_glued T u).1 ⟨σ,hs⟩
    let i := σ.symm (s.castAdd t)
    have hv : (glued T u i).val = s.val := congrArg Fin.val hp
    have hi : i ∈ T := lower_label (T := T) (u := u) (by rw [hv]; exact s.isLt)
    refine ⟨⟨hsplit.1, ⟨i, hi⟩, Fin.ext ((low_val T u i hi).symm.trans hv), ?_⟩, hsplit.2⟩
    have hd := congrFun ((Greedy.valid u.1).deterministic (left_run T u hs)) ⟨i,hi⟩
    exact hd.trans ((clip_some _ _).2 (congrArg Fin.val (σ.apply_symm_apply (s.castAdd t))))
  · rintro ⟨⟨hf, i, hp, hd⟩, hr⟩
    obtain ⟨σ,hs⟩ := (success_glued T u).2 ⟨hf,hr⟩
    have hc := congrFun ((Greedy.valid u.1).deterministic (left_run T u hs)) i
    have hs' : σ i.val = s.castAdd t := Fin.ext ((clip_some _ _).1 (hc.symm.trans hd))
    refine ⟨σ,hs, ?_⟩
    rw [← hs', σ.symm_apply_apply]
    apply Fin.ext
    rw [low_val T u i i.property, hs']
    exact congrArg Fin.val hp

end StreetSplit

/-- Uncollapsed contribution of first hole k+1. The inner sum runs over the
number of cars preferring the marked prefix, rather than over parking outcomes. -/
def holeMass (d n k : ℕ) : ℚ :=
  let u := d-k
  let r := n-(d+2)+1
  let kernel := ∑ i ∈ range r, (i+1) * (u+1+r).choose (u+1+i+1) *
    (u+1)^(u+1+i+1) * r^(r-i-1)
  (n.choose k : ℚ) * ((k : ℚ)+1)^k * (kernel : ℚ) /
    (2*((d : ℚ)+2)*((u : ℚ)+1)*(r : ℚ))

/-- The quantified combinatorial bridge, before applying the binomial telescope.
It asserts the result of shuffling left and right cars and applying circular
parking enumeration in the shorter streets. -/
def FirstHoleDecomposition (d : ℕ) : Prop :=
  ∀ (n : ℕ) (hn : d+2 ≤ n),
    ((d : ℚ)+3)/(2*((d : ℚ)+2)) * ((n : ℚ)+1)^(n-1) -
    (luckyCount n ⟨d+1, by omega⟩ : ℚ) = ∑ k ∈ range (d+1), holeMass d n k

/-- The chance that the endpoint is lucky before conditioning on a full street. -/
def spotRate (j : ℕ) : ℚ := ((j : ℚ)+1)/(2*(j : ℚ))

def squareWords (k : ℕ) : ℕ := (k+1)^(k-1)

/-- Choose the labels using the prefix and successfully park the other subword. -/
noncomputable def ways (d n i : ℕ) : ℚ :=
  (n.choose (d+2+i) : ℚ) * (Circle.linearWords (n-(d+2)) (n-(d+2+i))).card

/-- A first hole has k positions to its left. -/
def classSize (d i k : ℕ) : ℚ :=
  ((d+2+i).choose k : ℚ) * (squareWords k : ℚ) *
    ((d-k+1 : ℕ) : ℚ)^(d+2+i-k)

def TotalSplit (d : ℕ) : Prop :=
  ∀ n : ℕ, d+2 ≤ n → ((n : ℚ)+1)^(n-1) =
    ∑ i ∈ range (n-(d+2)+1), ways d n i * prefixFull (d+2) (d+2+i)

def LuckySplit (d : ℕ) : Prop :=
  ∀ (n : ℕ) (hn : d+2 ≤ n), (luckyCount n ⟨d+1,by omega⟩ : ℚ) =
    ∑ i ∈ range (n-(d+2)+1), ways d n i * prefixLucky (d+1) (d+2+i)

def HoleSplit (d : ℕ) : Prop :=
  ∀ i : ℕ, spotRate (d+2) * prefixFull (d+2) (d+2+i) - prefixLucky (d+1) (d+2+i) =
    ∑ k ∈ range (d+1), (spotRate (d-k+1) - spotRate (d+2)) * classSize d i k

private theorem ways_eval (d n i : ℕ) (hn : d+2 ≤ n) (hi : i < n-(d+2)+1) :
    let r := n-(d+2)+1
    let m := d+2+i
    ways d n i = (n.choose m : ℚ) * ((r : ℚ)^(n-m) * (i+1 : ℕ) / (r : ℚ)) := by
  dsimp only
  let r := n-(d+2)+1
  let m := d+2+i
  have rem : r-(n-m) = i+1 := by dsimp [r,m]; omega
  have h := Circle.linear_word_count (n-(d+2)) (n-m)
  change r * (Circle.linearWords (n-(d+2)) (n-m)).card = r^(n-m)*(r-(n-m)) at h
  rw [rem] at h
  have eqn : (r : ℚ) * (Circle.linearWords (n-(d+2)) (n-m)).card =
      (r : ℚ)^(n-m) * (i+1 : ℕ) := by exact_mod_cast h
  have hr : (r : ℚ) ≠ 0 := by dsimp [r]; positivity
  unfold ways
  congr 1
  apply (eq_div_iff hr).2
  exact (mul_comm ..).trans eqn

private theorem rate_difference (d k : ℕ) (hk : k ≤ d) :
    spotRate (d-k+1) - spotRate (d+2) =
      ((k : ℚ)+1)/(2*((d+2 : ℕ) : ℚ)*((d-k+1 : ℕ) : ℚ)) := by
  let j := d+2
  let q := d-k+1
  have h : j = q + k + 1 := by dsimp [j,q]; omega
  have hj : (j : ℚ) ≠ 0 := by dsimp [j]; positivity
  have hq : (q : ℚ) ≠ 0 := by dsimp [q]; positivity
  change ((q : ℚ)+1)/(2*(q : ℚ)) - ((j : ℚ)+1)/(2*(j : ℚ)) =
    ((k : ℚ)+1)/(2*(j : ℚ)*(q : ℚ))
  field_simp
  rw [h]
  push_cast
  ring

private theorem squareWords_mul (k : ℕ) :
    ((k : ℚ)+1) * (squareWords k : ℚ) = ((k : ℚ)+1)^k := by
  cases k with
  | zero => norm_num [squareWords]
  | succ k => simp [squareWords, pow_succ, mul_comm]

private def columnFactor (d n k : ℕ) : ℚ :=
  (n.choose k : ℚ) * ((k : ℚ)+1)^k /
    (2*((d+2 : ℕ) : ℚ)*((d-k+1 : ℕ) : ℚ)*((n-(d+2)+1 : ℕ) : ℚ))

private def columnTerm (d n i k : ℕ) : ℕ :=
  let q := d-k+1
  let r := n-(d+2)+1
  (i+1) * (q+r).choose (q+i+1) * q^(q+i+1) * r^(r-i-1)

private theorem joint_mass (d n i k : ℕ) (hn : d+2 ≤ n)
    (hi : i < n-(d+2)+1) (hk : k ≤ d) :
    ways d n i * ((spotRate (d-k+1) - spotRate (d+2)) * classSize d i k) =
      columnFactor d n k * (columnTerm d n i k : ℚ) := by
  let m := d+2+i
  let j := d+2
  let r := n-(d+2)+1
  let q := d-k+1
  have hr : n-m = r-i-1 := by dsimp [m,r]; omega
  have hq : m-k = q+i+1 := by dsimp [m,q]; omega
  have hqr : n-k = q+r := by dsimp [q,r]; omega
  have choose : (n.choose m : ℚ) * (m.choose k : ℚ) =
      (n.choose k : ℚ) * ((q+r).choose (q+i+1) : ℚ) := by
    exact_mod_cast (Nat.choose_mul (n := n) (k := m) (s := k) (by dsimp [m]; omega)).trans
      (by rw [hq,hqr])
  rw [ways_eval d n i hn hi, rate_difference d k hk]
  change (n.choose m : ℚ) * ((r : ℚ)^(n-m) * (i+1 : ℕ) / (r : ℚ)) *
      ((((k : ℚ)+1)/(2*(j : ℚ)*(q : ℚ))) *
        ((m.choose k : ℚ)*(squareWords k : ℚ)*(q : ℚ)^(m-k))) = _
  rw [hr,hq]
  calc
    _ = ((n.choose m : ℚ) * (m.choose k : ℚ)) *
        (((k : ℚ)+1)*(squareWords k : ℚ)) *
        ((i+1 : ℕ) : ℚ) * (q : ℚ)^(q+i+1) * (r : ℚ)^(r-i-1) /
        (2*(j : ℚ)*(q : ℚ)*(r : ℚ)) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    _ = _ := by
      rw [choose, squareWords_mul]
      unfold columnFactor columnTerm
      push_cast
      dsimp [j,q,r]
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

private theorem column_sum (d n k : ℕ) :
    (∑ i ∈ range (n-(d+2)+1), columnFactor d n k * (columnTerm d n i k : ℚ)) =
      holeMass d n k := by
  rw [← Finset.mul_sum]
  unfold holeMass columnFactor columnTerm
  push_cast
  ring

/-- The two full-street shuffles and the short-street hole partition give
the first-hole contributions, including the empty right street. -/
theorem decomposition_of_splits (d : ℕ) (hT : TotalSplit d) (hL : LuckySplit d)
    (hH : HoleSplit d) : FirstHoleDecomposition d := by
  intro n hn
  have rate : spotRate (d+2) = ((d : ℚ)+3)/(2*((d : ℚ)+2)) := by
    unfold spotRate
    push_cast
    ring
  rw [← rate, hT n hn, hL n hn, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ range (n-(d+2)+1), ∑ k ∈ range (d+1),
        ways d n i * ((spotRate (d-k+1) - spotRate (d+2)) * classSize d i k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, ← hH i]
      ring
    _ = ∑ k ∈ range (d+1), holeMass d n k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [← column_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact joint_mass d n i k hn (mem_range.mp hi) (by simpa using mem_range.mp hk)

#print axioms decomposition_of_splits

namespace StreetSplit

open Shuffle

private def globalTest {n : ℕ} (p : Fin n → Fin n) : Option (Fin n) → Prop
  | none => ∃ σ, Parks p σ
  | some s => Lucky p s

private def leftTest {I S : Type*} [LinearOrder I] [WellFoundedLT I] [LinearOrder S] [Fintype S]
    (p : I → S) : Option S → Prop
  | none => Fills p
  | some s => Fills p ∧ EndpointLucky p s

private theorem reindex_values {I J S : Type*} [LinearOrder I] [LinearOrder J]
    [WellFoundedLT I] [WellFoundedLT J] [LinearOrder S] [Fintype S]
    (w : I → S) (e : J ≃o I) :
    Greedy.execute (fun i => w (e i)) = fun i => Greedy.execute w (e i) := by
  funext i
  have h := congrFun (Greedy.execute_reindex w e (OrderIso.refl S)) i
  cases he : Greedy.execute w (e i) <;> simpa [he] using h

private theorem reindex_tests {I J S : Type*} [LinearOrder I] [LinearOrder J]
    [WellFoundedLT I] [WellFoundedLT J] [LinearOrder S] [Fintype S]
    (w : I → S) (e : J ≃o I) :
    (Fills w ↔ Fills (fun i => w (e i))) ∧ (AllPark w ↔ AllPark (fun i => w (e i))) ∧
      ∀ s, EndpointLucky w s ↔ EndpointLucky (fun i => w (e i)) s := by
  unfold Fills AllPark EndpointLucky
  rw [reindex_values]
  constructor
  · constructor
    · intro h s
      obtain ⟨i, hi⟩ := h s
      exact ⟨e.symm i, by simpa using hi⟩
    · intro h s
      obtain ⟨i, hi⟩ := h s
      exact ⟨e i,hi⟩
  constructor
  · constructor
    · exact fun h i => h (e i)
    · intro h i
      simpa using h (e.symm i)
  · intro s
    constructor
    · rintro ⟨i, hi, he⟩
      exact ⟨e.symm i, by simpa using hi, by simpa using he⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨e i,hi,he⟩

private noncomputable def lowWays {j : ℕ} (s : Option (Fin j)) (m : ℕ) : ℕ :=
  countWhere (fun p : Fin m → Fin j => leftTest p s)

private theorem left_rank {n j : ℕ} (T : Finset (Fin n)) (s : Option (Fin j)) :
    countWhere (fun w : T → Fin j => leftTest w s) = lowWays s T.card := by
  classical
  let e := T.orderIsoOfFin rfl
  apply countWhere_congr (Equiv.arrowCongr e.symm.toEquiv (Equiv.refl _))
  intro w
  change leftTest w s ↔ leftTest (fun i => w (e i)) s
  cases s with
  | none => exact (reindex_tests w e).1
  | some s => exact and_congr (reindex_tests w e).1 ((reindex_tests w e).2.2 s)

private theorem countWhere_linear {m t : ℕ} :
    countWhere (fun p : Fin m → Fin t => AllPark p) = (Circle.linearWords t m).card := by
  classical
  unfold countWhere
  congr 1
  apply Finset.ext
  intro p
  rw [mem_filter, Circle.mem_linearWords_iff]
  simp only [mem_univ, true_and, AllPark]

private theorem right_rank {n t : ℕ} (T : Finset (Fin n)) :
    countWhere (fun w : ↥(Tᶜ) → Fin t => AllPark w) = (Circle.linearWords t (n-T.card)).card := by
  classical
  let e := Tᶜ.orderIsoOfFin (show Tᶜ.card = n-T.card by simp [card_compl])
  rw [← countWhere_linear]
  apply countWhere_congr (Equiv.arrowCongr e.symm.toEquiv (Equiv.refl _))
  intro w
  exact (reindex_tests w e).2.1

private theorem full_count (j t : ℕ) (s : Option (Fin j)) :
    countWhere (fun w : Fin (j+t) → Fin (j+t) => globalTest w (s.map (Fin.castAdd t))) =
      ∑ m ∈ range (j+t+1), (j+t).choose m *
        (lowWays s m * (Circle.linearWords t (j+t-m)).card) := by
  classical
  let e := Equiv.arrowCongr (Equiv.refl (Fin (j+t))) (finSumFinEquiv (m := j) (n := t))
  let P (w : Fin (j+t) → Fin j ⊕ Fin t) := globalTest (e w) (s.map (Fin.castAdd t))
  calc
    _ = countWhere P := (countWhere_congr e P _ (fun _ => Iff.rfl)).symm
    _ = _ := by
      apply by_size (j+t) P (fun _ w => leftTest w s) (fun _ w => AllPark w)
        (lowWays s) (fun m => (Circle.linearWords t m).card)
      · intro T u
        cases s with
        | none => exact success_glued T u
        | some a => exact lucky_glued T u a
      · intro T
        exact left_rank T s
      · intro T
        exact right_rank T

private theorem lowWays_zero {j m : ℕ} (s : Option (Fin j)) (hm : m < j) :
    lowWays s m = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have h : leftTest w s := (mem_filter.mp hw).2
  have hf : Fills w := by cases s <;> first | exact h | exact h.1
  have bound := occupied_bound (Greedy.execute w) univ univ (by
    intro a _
    obtain ⟨i,hi⟩ := hf a
    exact ⟨i,mem_univ _,hi⟩)
  simp only [card_univ, Fintype.card_fin] at bound
  omega

private theorem full_count_tail (j t : ℕ) (s : Option (Fin j)) :
    countWhere (fun w : Fin (j+t) → Fin (j+t) => globalTest w (s.map (Fin.castAdd t))) =
      ∑ i ∈ range (t+1), (j+t).choose (j+i) *
        (lowWays s (j+i) * (Circle.linearWords t (j+t-(j+i))).card) := by
  rw [full_count, Nat.add_assoc, sum_range_add]
  have hz : (∑ m ∈ range j, (j+t).choose m *
      (lowWays s m * (Circle.linearWords t (j+t-m)).card)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [lowWays_zero s (mem_range.mp hi)]
    simp
  rw [hz, zero_add]

private theorem total_literal (n : ℕ) :
    countWhere (fun w : Fin n → Fin n => globalTest w none) = (n+1)^(n-1) := by
  rw [← Circle.square_count, ← countWhere_linear]
  apply countWhere_congr (Equiv.refl _)
  intro w
  exact exists_parks_iff_all w

theorem total_split (d : ℕ) : TotalSplit d := by
  intro n hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  let j := d+2
  have H := full_count_tail j t none
  change countWhere (fun w : Fin (j+t) → Fin (j+t) => globalTest w none) = _ at H
  rw [total_literal] at H
  change ((↑(j+t) : ℚ)+1)^(j+t-1) = ∑ i ∈ range (j+t-j+1), ways d (j+t) i * prefixFull j (j+i)
  rw [Nat.add_sub_cancel_left]
  have H' := congrArg (fun x : ℕ => (x : ℚ)) H
  push_cast at H'
  push_cast
  rw [H']
  apply sum_congr rfl
  intro i hi
  change _ = ((j+t).choose (j+i) : ℚ) * (Circle.linearWords (j+t-j) (j+t-(j+i))).card *
    (lowWays (none : Option (Fin j)) (j+i) : ℚ)
  rw [Nat.add_sub_cancel_left]
  ring

theorem lucky_split (d : ℕ) : LuckySplit d := by
  intro n hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  let j := d+2
  let s : Fin j := Fin.last (d+1)
  have H := full_count_tail j t (some s)
  change luckyCount (j+t) (s.castAdd t) = _ at H
  change (luckyCount (j+t) (s.castAdd t) : ℚ) =
    ∑ i ∈ range (j+t-j+1), ways d (j+t) i * prefixLucky (d+1) (j+i)
  rw [Nat.add_sub_cancel_left, H]
  push_cast
  apply sum_congr rfl
  intro i hi
  have hl : prefixLucky (d+1) (j+i) = lowWays (some s) (j+i) := by
    unfold prefixLucky lowWays
    rw [← countWhere_filter]
    simp only [leftTest, s]
    apply countWhere_congr (Equiv.refl _)
    intro p
    rfl
  rw [hl]
  change _ = ((j+t).choose (j+i) : ℚ) * (Circle.linearWords (j+t-j) (j+t-(j+i))).card *
    (lowWays (some s) (j+i) : ℚ)
  rw [Nat.add_sub_cancel_left]
  ring

end StreetSplit

namespace FirstHole

/-- The first unoccupied spot in a short-street transcript. -/
def At {m j : ℕ} (p : Fin m → Fin j) (h : Fin j) : Prop :=
  (∀ i, Greedy.execute p i ≠ some h) ∧
    ∀ s < h, ∃ i, Greedy.execute p i = some s

private def early {m : ℕ} (c : Fin m) (k : Fin c.val) : Fin m :=
  ⟨k.val, k.isLt.trans c.isLt⟩

private def late {m : ℕ} (c : Fin m) (k : Fin (m-c.val-1)) : Fin m :=
  ⟨c.val+1+k.val, by have := c.isLt; have := k.isLt; omega⟩

/-- Split a preference word before, at and after a specified arrival. -/
private def splitAt {α : Type*} {m : ℕ} (c : Fin m) :
    (Fin m → α) ≃ (Fin c.val → α) × α × (Fin (m-c.val-1) → α) where
  toFun w := (w ∘ early c, w c, w ∘ late c)
  invFun u i :=
    if h : i.val < c.val then u.1 ⟨i.val,h⟩ else
      if e : i.val = c.val then u.2.1 else
        u.2.2 ⟨i.val-c.val-1, by have := i.isLt; omega⟩
  left_inv w := by
    funext i
    dsimp only
    split
    · rfl
    · split
      · rename_i h
        exact congrArg w (Fin.ext h.symm)
      · apply congrArg w
        apply Fin.ext
        dsimp [late]
        omega
  right_inv u := by
    apply Prod.ext
    · funext k
      dsimp only [Function.comp_apply]
      exact dite_eq_left (show (early c k).val < c.val from k.isLt)
    · apply Prod.ext
      · simp
      · funext k
        have h₁ : ¬ (late c k).val < c.val := by dsimp [late]; omega
        have h₂ : (late c k).val ≠ c.val := by dsimp [late]; omega
        dsimp only [Function.comp_apply]
        rw [dite_eq_right h₁, dite_eq_right h₂]
        apply congrArg u.2.2
        apply Fin.ext
        dsimp [late]
        omega

private theorem short_early {m t : ℕ} {w : Fin m → Fin t}
    {out : Fin m → Option (Fin t)} (h : ShortRun w out) (c : Fin m) :
    ShortRun (w ∘ early c) (out ∘ early c) where
  unique i k s hi hk := Fin.ext (congrArg (fun z : Fin m => z.val) (h.unique _ _ s hi hk))
  forward i s hi := h.forward _ s hi
  skipped i s hi v hp hv := by
    obtain ⟨k,hk,he⟩ := h.skipped _ s hi v hp hv
    have hk' : k.val < i.val := hk
    exact ⟨⟨k.val,hk'.trans i.isLt⟩,hk',he⟩
  overflow i hi v hp := by
    obtain ⟨k,hk,he⟩ := h.overflow _ hi v hp
    have hk' : k.val < i.val := hk
    exact ⟨⟨k.val,hk'.trans i.isLt⟩,hk',he⟩

/-- A car preferring the final spot takes it precisely when the earlier
preferences leave that designated circular position empty. -/
private theorem at_last {m b : ℕ} (w : Fin m → Fin (b+1)) (c : Fin m)
    (hp : w c = Fin.last b) :
    Greedy.execute w c = some (Fin.last b) ↔
      w ∘ early c ∈ Circle.emptyWords c.val (Fin.last b) := by
  have run := Greedy.valid w
  change _ ↔ _ ∈ univ.filter _
  simp only [mem_filter, mem_univ, true_and]
  rw [Circle.holes, Circle.cut_circle, Circle.linearRun_free_iff (short_early run c)]
  constructor
  · intro h k he
    have ne : early c k ≠ c := fun eq => k.isLt.ne (congrArg Fin.val eq)
    exact ne (run.unique _ _ _ he h)
  · intro h
    cases ho : Greedy.execute w c with
    | none =>
      obtain ⟨k,hk,he⟩ := run.overflow c ho (Fin.last b) hp.le
      exact (h ⟨k.val,hk⟩ he).elim
    | some s =>
      have le := run.forward c s ho
      rw [hp] at le
      exact congrArg some (le_antisymm (Fin.le_last _) le)

private theorem arrival_count {m b : ℕ} (c : Fin m) :
    Shuffle.countWhere (fun w : Fin m → Fin (b+1) =>
      w c = Fin.last b ∧ Greedy.execute w c = some (Fin.last b)) =
      (Circle.emptyWords c.val (Fin.last b)).card * (b+1)^(m-c.val-1) := by
  classical
  let D := Circle.emptyWords c.val (Fin.last b)
  let E : Finset (Fin c.val → Fin (b+1)) := D
  let tail : Finset (Fin (m-c.val-1) → Fin (b+1)) := univ
  let P := E ×ˢ (({Fin.last b} : Finset (Fin (b+1))) ×ˢ tail)
  calc
    _ = Shuffle.countWhere (fun u => u ∈ P) := by
      apply Shuffle.countWhere_congr (splitAt c)
      intro w
      change _ ↔ (w ∘ early c, w c, w ∘ late c) ∈ P
      simp only [P, E, D, tail, mem_product, mem_singleton, mem_univ, and_true]
      exact ⟨fun ⟨hp,ho⟩ => ⟨(at_last w c hp).1 ho,hp⟩,
        fun ⟨ho,hp⟩ => ⟨hp,(at_last w c hp).2 ho⟩⟩
    _ = _ := by
      have hp : univ.filter (fun x => x ∈ P) = P := by
        ext x
        exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
      rw [Shuffle.countWhere_filter, hp]
      simp only [P,E,D,tail,card_product, card_singleton,one_mul,card_univ,Fintype.card_fun,
        Fintype.card_fin]

/-- Disjointly count last-spot lucky words by the index of its occupant. -/
theorem endpoint_sum (b m : ℕ) :
    prefixEndpoint b m = ∑ c : Fin m, (Circle.emptyWords c.val (Fin.last b)).card *
      (b+1)^(m-c.val-1) := by
  classical
  let A (c : Fin m) := univ.filter (fun w : Fin m → Fin (b+1) =>
    w c = Fin.last b ∧ Greedy.execute w c = some (Fin.last b))
  have he : univ.filter (fun w : Fin m → Fin (b+1) => EndpointLucky w (Fin.last b)) =
      univ.biUnion A := by
    ext w
    constructor
    · intro hw
      obtain ⟨c,hp,ho⟩ := (mem_filter.mp hw).2
      exact mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨mem_univ _,hp,ho⟩⟩
    · intro hw
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp hw
      exact mem_filter.mpr ⟨mem_univ _,c,(mem_filter.mp hc).2⟩
  unfold prefixEndpoint
  rw [he, card_biUnion]
  · apply sum_congr rfl
    intro c _
    have h := arrival_count (b := b) c
    rw [Shuffle.countWhere_filter] at h
    exact h
  · intro c _ k _ hck
    apply disjoint_left.mpr
    intro w hc hk
    exact hck ((Greedy.valid w).unique c k _ (mem_filter.mp hc).2.2 (mem_filter.mp hk).2.2)

/-- The unconditional mean is already attained once the street has as many
arrivals as spots, including a street of one spot. -/
theorem endpoint_rate (b m : ℕ) (hm : b+1 ≤ m) :
    (prefixEndpoint b m : ℚ) = spotRate (b+1) * ((b+1 : ℕ) : ℚ)^m := by
  let j := b+1
  have hj : 0 < j := Nat.succ_pos _
  have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne'
  have term (c : Fin m) :
      ((Circle.emptyWords c.val (Fin.last b)).card * j^(m-c.val-1) : ℕ) =
      ((↑(j-c.val) : ℚ)/(j : ℚ)^2) * (j : ℚ)^m := by
    have pollak : j * (Circle.emptyWords c.val (Fin.last b)).card = j^c.val*(j-c.val) :=
      Circle.marked_hole_count b c.val (Fin.last b)
    have hk : c.val+(m-c.val-1)+1 = m := by have := c.isLt; omega
    have integer : ((Circle.emptyWords c.val (Fin.last b)).card * j^(m-c.val-1))*j^2 =
        (j-c.val)*j^m := by
      calc
        _ = (j*(Circle.emptyWords c.val (Fin.last b)).card)*j^(m-c.val-1)*j := by ring
        _ = (j-c.val)*(j^c.val*j^(m-c.val-1)*j) := by rw [pollak]; ring
        _ = _ := by rw [← pow_add, ← pow_succ, hk]
    field_simp [hj']
    exact_mod_cast integer
  have trunc : (∑ c ∈ range m, (↑(j-c) : ℚ)/(j : ℚ)^2) =
      ∑ c ∈ range j, ((j : ℚ)-c)/(j : ℚ)^2 := by
    calc
      _ = ∑ c ∈ range j, (↑(j-c) : ℚ)/(j : ℚ)^2 := by
        symm
        apply sum_subset (fun a ha => mem_range.mpr ((mem_range.mp ha).trans_le hm))
        intro c hc hn
        have hcj : j ≤ c := Nat.le_of_not_gt (fun h => hn (mem_range.mpr h))
        simp [Nat.sub_eq_zero_of_le hcj]
      _ = _ := by
        apply sum_congr rfl
        intro c hc
        rw [Nat.cast_sub (le_of_lt (mem_range.mp hc))]
  rw [endpoint_sum, Nat.cast_sum]
  change (∑ c : Fin m, (↑((Circle.emptyWords c.val (Fin.last b)).card * j^(m-c.val-1)) : ℚ)) =
    spotRate j * (j : ℚ)^m
  simp_rw [term]
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun a => (↑(j-a) : ℚ)/(j : ℚ)^2) m, trunc, mean_last_rate j hj]
  rfl

private def lower {k d : ℕ} (hk : k ≤ d) (s : Fin k) : Fin (d+2) :=
  ⟨s.val, by have := s.isLt; omega⟩

private def upper {k d : ℕ} (hk : k ≤ d) (s : Fin (d-k+1)) : Fin (d+2) :=
  ⟨k+1+s.val, by have := s.isLt; omega⟩

private def gap {k d : ℕ} (hk : k ≤ d) : Fin (d+2) := ⟨k,by omega⟩

private def expand {k d : ℕ} (hk : k ≤ d) : Fin k ⊕ Fin (d-k+1) → Fin (d+2) :=
  Sum.elim (lower hk) (upper hk)

private theorem expand_inj {k d : ℕ} (hk : k ≤ d) : Function.Injective (expand hk) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  cases a with
  | inl x =>
    cases b with
    | inl y => exact congrArg Sum.inl (Fin.ext hv)
    | inr y => dsimp [expand,lower,upper] at hv; have := x.isLt; omega
  | inr x =>
    cases b with
    | inl y => dsimp [expand,lower,upper] at hv; have := y.isLt; omega
    | inr y =>
      apply congrArg Sum.inr
      apply Fin.ext
      dsimp [expand,upper] at hv
      omega

private theorem avoid_count {m k d : ℕ} (hk : k ≤ d)
    (P : (Fin m → Fin (d+2)) → Prop)
    (avoid : ∀ p, P p → ∀ i, p i ≠ gap hk) :
    Shuffle.countWhere P = Shuffle.countWhere (fun w => P (expand hk ∘ w)) := by
  classical
  symm
  unfold Shuffle.countWhere
  apply card_bij (fun w _ => expand hk ∘ w)
  · intro w hw; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
  · intro w _ v _ h; exact funext (fun i => expand_inj hk (congrFun h i))
  · intro p hp
    have inv (i : Fin m) : ∃ x, expand hk x = p i := by
      have hn : (p i).val ≠ k := fun h => avoid p (mem_filter.mp hp).2 i (Fin.ext h)
      by_cases h : (p i).val < k
      · exact ⟨Sum.inl ⟨_,h⟩,Fin.ext rfl⟩
      · have lt := (p i).isLt
        refine ⟨Sum.inr ⟨(p i).val-(k+1),by omega⟩,Fin.ext ?_⟩
        dsimp [expand,upper]
        omega
    choose w hw using inv
    have he : expand hk ∘ w = p := funext hw
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,he ▸ (mem_filter.mp hp).2⟩,he⟩

private def mixed {k d m : ℕ} (hk : k ≤ d) (T : Finset (Fin m))
    (u : T → Fin k) (v : ↥(Tᶜ) → Fin (d-k+1)) :=
  expand hk ∘ Shuffle.join T (u,v)

private theorem mixed_lo {k d m : ℕ} (hk : k ≤ d) {T : Finset (Fin m)}
    (u : T → Fin k) (v : ↥(Tᶜ) → Fin (d-k+1)) (i : T) :
    mixed hk T u v i.val = lower hk (u i) := by simp [mixed,Shuffle.join,i.property,expand]

private theorem mixed_hi {k d m : ℕ} (hk : k ≤ d) {T : Finset (Fin m)}
    (u : T → Fin k) (v : ↥(Tᶜ) → Fin (d-k+1)) (i : ↥(Tᶜ)) :
    mixed hk T u v i.val = upper hk (v i) := by
  simp [mixed,Shuffle.join,mem_compl.mp i.property,expand]

private theorem mixed_low_iff {k d m : ℕ} (hk : k ≤ d) {T : Finset (Fin m)}
    (u : T → Fin k) (v : ↥(Tᶜ) → Fin (d-k+1)) (i : Fin m) :
    mixed hk T u v i < gap hk ↔ i ∈ T := by
  by_cases hi : i ∈ T
  · exact ⟨fun _ => hi,fun _ => by rw [mixed_lo hk u v ⟨i,hi⟩]; exact (u ⟨i,hi⟩).isLt⟩
  · rw [mixed_hi hk u v ⟨i,mem_compl.mpr hi⟩]
    change k+1+(v _).val < k ↔ _
    simp only [hi, iff_false, Nat.not_lt]
    omega

private theorem left_of_hole {k d m : ℕ} (hk : k ≤ d) {T : Finset (Fin m)}
    (u : T → Fin k) (v : ↥(Tᶜ) → Fin (d-k+1))
    (h : At (mixed hk T u v) (gap hk)) : T.card = k ∧ AllPark u := by
  classical
  let w := mixed hk T u v
  have run := Greedy.valid w
  have eq : univ.filter (fun i => w i < gap hk) = T := by
    ext i; simp [w,mixed_low_iff]
  have hc := first_hole_card run (gap hk) h.1 h.2
  rw [eq] at hc
  refine ⟨hc, (parks_iff_suffix_capacity (Greedy.valid u)).2 ?_⟩
  have dest (i : T) : ∃ s : Fin k, Greedy.execute w i.val = some (lower hk s) ∧ u i ≤ s := by
    have low := (mixed_low_iff hk u v i.val).2 i.property
    obtain ⟨z,hz,he⟩ := (hole_barrier run _ h.1 i.val).1 low.le
    have hp := run.forward _ _ he
    change mixed hk T u v i.val ≤ z at hp
    rw [mixed_lo] at hp
    exact ⟨⟨z.val,hz⟩,he,hp⟩
  choose dest hd hle using dest
  intro a
  apply card_le_card_of_injOn dest
  · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans (hle i)⟩
  · intro i _ l _ he
    apply Subtype.ext
    exact run.unique _ _ _ (hd i) (by simpa [he] using hd l)

private noncomputable def combined {k d m : ℕ} (hk : k ≤ d) (T : Finset (Fin m))
    (u : T → Fin k) (v : ↥(Tᶜ) → Fin (d-k+1)) (i : Fin m) : Option (Fin (d+2)) :=
  if h : i ∈ T then (Greedy.execute u ⟨i,h⟩).map (lower hk)
  else (Greedy.execute v ⟨i,mem_compl.mpr h⟩).map (upper hk)

private theorem left_land {k d m : ℕ} (hk : k ≤ d) {T : Finset (Fin m)}
    (u : T → Fin k) (v : ↥(Tᶜ) → Fin (d-k+1)) (a : T) {s}
    (h : Greedy.execute u a = some s) :
    combined hk T u v a.val = some (lower hk s) := by simp [combined,a.property,h]

private theorem right_land {k d m : ℕ} (hk : k ≤ d) {T : Finset (Fin m)}
    (u : T → Fin k) (v : ↥(Tᶜ) → Fin (d-k+1)) (a : ↥(Tᶜ)) {s}
    (h : Greedy.execute v a = some s) :
    combined hk T u v a.val = some (upper hk s) := by
  simp [combined,mem_compl.mp a.property,h]

private theorem which_lands {k d m : ℕ} (hk : k ≤ d) {T : Finset (Fin m)}
    (u : T → Fin k) (v : ↥(Tᶜ) → Fin (d-k+1)) {i s}
    (h : combined hk T u v i = some s) :
    (∃ a : T, ∃ z, a.val = i ∧ Greedy.execute u a = some z ∧ lower hk z = s) ∨
    (∃ a : ↥(Tᶜ), ∃ z, a.val = i ∧ Greedy.execute v a = some z ∧ upper hk z = s) := by
  by_cases ha : i ∈ T
  · obtain ⟨z,hz,he⟩ := Option.map_eq_some_iff.mp
      (show (Greedy.execute u ⟨i,ha⟩).map (lower hk) = some s by simpa [combined,ha] using h)
    exact Or.inl ⟨_,z,rfl,hz,he⟩
  · obtain ⟨z,hz,he⟩ := Option.map_eq_some_iff.mp
      (show (Greedy.execute v ⟨i,mem_compl.mpr ha⟩).map (upper hk) = some s by
        simpa [combined,ha] using h)
    exact Or.inr ⟨_,z,rfl,hz,he⟩

private theorem up_preimage {k d : ℕ} (hk : k ≤ d) (s : Fin (d+2)) (hs : k < s.val) :
    ∃ v, upper hk v = s := by
  have := s.isLt
  exact ⟨⟨s.val-(k+1), by omega⟩, Fin.ext (by dsimp [upper]; omega)⟩

private theorem upper_inj {k d : ℕ} (hk : k ≤ d) : Function.Injective (upper hk) := by
  intro a b h
  have h' := congrArg Fin.val h
  apply Fin.ext
  dsimp [upper] at h'
  omega

private theorem separate {k d : ℕ} (hk : k ≤ d) (a : Fin k) (b : Fin (d-k+1)) :
    lower hk a ≠ upper hk b := by
  intro e
  have he := congrArg Fin.val e
  dsimp [lower,upper] at he
  have := a.isLt
  omega

/-- Every left car parks on the left. Skipped spots on either side therefore
belong to that side, and only a right car can overflow. -/
private theorem combined_valid {k d m : ℕ} (hk : k ≤ d) {T : Finset (Fin m)}
    (u : T → Fin k) (v : ↥(Tᶜ) → Fin (d-k+1)) (hu : AllPark u) :
    ShortRun (mixed hk T u v) (combined hk T u v) := by
  have L := Greedy.valid u
  have R := Greedy.valid v
  constructor
  · intro i j s hi hj
    rcases which_lands hk u v hi with ⟨a,x,rfl,hx,rfl⟩ | ⟨a,x,rfl,hx,rfl⟩
    · rcases which_lands hk u v hj with ⟨b,y,rfl,hy,e⟩ | ⟨b,y,rfl,hy,e⟩
      · have he : y = x := Fin.ext (congrArg (fun z : Fin (d+2) => z.val) e)
        subst y
        exact congrArg Subtype.val (L.unique _ _ _ hx hy)
      · exact (separate hk x y e.symm).elim
    · rcases which_lands hk u v hj with ⟨b,y,rfl,hy,e⟩ | ⟨b,y,rfl,hy,e⟩
      · exact (separate hk y x e).elim
      · have he := upper_inj hk e
        subst y
        exact congrArg Subtype.val (R.unique _ _ _ hx hy)
  · intro i s hi
    rcases which_lands hk u v hi with ⟨a,x,rfl,hx,rfl⟩ | ⟨a,x,rfl,hx,rfl⟩
    · rw [mixed_lo]; exact L.forward a x hx
    · rw [mixed_hi]
      exact Nat.add_le_add_left (R.forward a x hx) _
  · intro i s hi z hp hz
    rcases which_lands hk u v hi with ⟨a,x,rfl,hx,rfl⟩ | ⟨a,x,rfl,hx,rfl⟩
    · rw [mixed_lo] at hp
      let y : Fin k := ⟨z.val, show z.val < k from (show z.val < x.val from hz).trans x.isLt⟩
      obtain ⟨b,hb,hy⟩ := L.skipped a x hx y hp hz
      exact ⟨b.val,hb,left_land hk u v b hy⟩
    · rw [mixed_hi] at hp
      have hgt : k < z.val := by
        change k+1+(v a).val ≤ z.val at hp
        omega
      obtain ⟨y,rfl⟩ := up_preimage hk z hgt
      have hp' : v a ≤ y := Nat.le_of_add_le_add_left hp
      have hz' : y < x := Nat.lt_of_add_lt_add_left hz
      obtain ⟨b,hb,hy⟩ := R.skipped a x hx y hp' hz'
      exact ⟨b.val,hb,right_land hk u v b hy⟩
  · intro i hi z hp
    by_cases hT : i ∈ T
    · obtain ⟨x,hx⟩ := hu ⟨i,hT⟩
      have hs := left_land hk u v ⟨i,hT⟩ hx
      simp [hi] at hs
    · let a : ↥(Tᶜ) := ⟨i,mem_compl.mpr hT⟩
      have ha : Greedy.execute v a = none := by simpa [combined,hT,a] using hi
      rw [mixed_hi hk u v a] at hp
      have hgt : k < z.val := by change k+1+(v a).val ≤ z.val at hp; omega
      obtain ⟨y,rfl⟩ := up_preimage hk z hgt
      obtain ⟨b,hb,hy⟩ := R.overflow a ha y (Nat.le_of_add_le_add_left hp)
      exact ⟨b.val,hb,right_land hk u v b hy⟩

private theorem hole_of_left {k d m : ℕ} (hk : k ≤ d) {T : Finset (Fin m)}
    (u : T → Fin k) (v : ↥(Tᶜ) → Fin (d-k+1)) (hc : T.card = k) (hu : AllPark u) :
    At (mixed hk T u v) (gap hk) := by
  have eq := (Greedy.valid _).deterministic (combined_valid hk u v hu)
  constructor
  · intro i hi
    rw [eq] at hi
    rcases which_lands hk u v hi with ⟨_,z,_,_,he⟩ | ⟨_,z,_,_,he⟩
    · exact z.isLt.ne (congrArg Fin.val he)
    · have e := congrArg Fin.val he
      dsimp [upper,gap] at e
      omega
  · intro s hs
    choose dst hd using hu
    have inj : Function.Injective dst := fun _ _ he => (Greedy.valid u).unique _ _ _
      (hd _) (by simpa [he] using hd _)
    have surj := ((Fintype.bijective_iff_injective_and_card dst).2
      ⟨inj,by simpa using hc⟩).2
    obtain ⟨a,ha⟩ := surj ⟨s.val,hs⟩
    have hh := hd a
    rw [ha] at hh
    exact ⟨a.val,by rw [eq]; exact left_land hk u v a hh⟩

private theorem endpoint_mixed {k d m : ℕ} (hk : k ≤ d) {T : Finset (Fin m)}
    (u : T → Fin k) (v : ↥(Tᶜ) → Fin (d-k+1)) (hu : AllPark u) :
    EndpointLucky (mixed hk T u v) (Fin.last (d+1)) ↔ EndpointLucky v (Fin.last (d-k)) := by
  have eq := (Greedy.valid _).deterministic (combined_valid hk u v hu)
  have last : upper hk (Fin.last (d-k)) = Fin.last (d+1) := Fin.ext (by dsimp [upper]; omega)
  constructor
  · rintro ⟨i,hp,hi⟩
    rw [eq,←last] at hi
    rcases which_lands hk u v hi with ⟨a,x,rfl,_,he⟩ | ⟨a,x,rfl,hx,he⟩
    · exact (separate hk _ _ he).elim
    · have h' := upper_inj hk he
      rw [h'] at hx
      rw [mixed_hi,←last] at hp
      exact ⟨a,upper_inj hk hp,hx⟩
  · rintro ⟨a,hp,hd⟩
    refine ⟨a.val,by rw [mixed_hi,hp,last],?_⟩
    rw [eq,←last]
    exact right_land hk u v a hd

private def requireEvent (flag : Bool) (P : Prop) := flag = true → P

private theorem class_count_nat (d m k : ℕ) (hk : k ≤ d) (hm : k ≤ m) (flag : Bool) :
    Shuffle.countWhere (fun w : Fin m → Fin (d+2) =>
      At w (gap hk) ∧ requireEvent flag (EndpointLucky w (Fin.last (d+1)))) =
      m.choose k * (squareWords k * (if flag then prefixEndpoint (d-k) (m-k)
        else (d-k+1)^(m-k))) := by
  classical
  let l (a : ℕ) := if a = k then squareWords k else 0
  let r (a : ℕ) := if flag then prefixEndpoint (d-k) a else (d-k+1)^a
  let P (w : Fin m → Fin (d+2)) :=
    At w (gap hk) ∧ requireEvent flag (EndpointLucky w (Fin.last (d+1)))
  let L (T : Finset (Fin m)) (u : T → Fin k) := T.card = k ∧ AllPark u
  let R (T : Finset (Fin m)) (v : ↥(Tᶜ) → Fin (d-k+1)) :=
    requireEvent flag (EndpointLucky v (Fin.last (d-k)))
  change Shuffle.countWhere P = _
  rw [avoid_count hk P (fun p h => no_preference_for_hole (Greedy.valid p) _ h.1.1)]
  have fac (T : Finset (Fin m)) (w : (T → Fin k) × (↥(Tᶜ) → Fin (d-k+1))) :
      P (expand hk ∘ Shuffle.join T w) ↔ L T w.1 ∧ R T w.2 := by
    obtain ⟨u,v⟩ := w
    change (At (mixed hk T u v) _ ∧ _) ↔ (_ ∧ _) ∧ _
    constructor
    · rintro ⟨h,he⟩
      have left := left_of_hole hk u v h
      exact ⟨left,fun f => (endpoint_mixed hk u v left.2).1 (he f)⟩
    · rintro ⟨⟨hc,hu⟩,he⟩
      exact ⟨hole_of_left hk u v hc hu,fun f => (endpoint_mixed hk u v hu).2 (he f)⟩
  have hl (T : Finset (Fin m)) : Shuffle.countWhere (L T) = l T.card := by
    by_cases hc : T.card = k
    · have same : L T = fun u => AllPark u := by funext u; simp [L,hc]
      rw [same]
      let e := T.orderIsoOfFin hc
      calc
        _ = Shuffle.countWhere (fun p : Fin k → Fin k => AllPark p) := by
          apply Shuffle.countWhere_congr (Equiv.arrowCongr e.symm.toEquiv (Equiv.refl _))
          intro w
          exact (StreetSplit.reindex_tests w e).2.1
        _ = _ := by rw [StreetSplit.countWhere_linear, Circle.square_count]; simp [l,hc,squareWords]
    · simp [L,l,hc,Shuffle.countWhere]
  have hr (T : Finset (Fin m)) : Shuffle.countWhere (R T) = r (m-T.card) := by
    let e := Tᶜ.orderIsoOfFin (show Tᶜ.card = m-T.card by rw [Finset.card_compl,Fintype.card_fin])
    cases flag with
    | false => simp [R,r,requireEvent,Shuffle.countWhere]
    | true =>
      change Shuffle.countWhere (fun p : ↥(Tᶜ) → Fin (d-k+1) => requireEvent true
        (EndpointLucky p (Fin.last (d-k)))) = prefixEndpoint (d-k) (m-T.card)
      have same : (fun p : ↥(Tᶜ) → Fin (d-k+1) => requireEvent true
          (EndpointLucky p (Fin.last (d-k)))) = fun p => EndpointLucky p (Fin.last (d-k)) := by
        funext p; simp [requireEvent]
      rw [same]
      apply Shuffle.countWhere_congr (Equiv.arrowCongr e.symm.toEquiv (Equiv.refl _))
        _ (fun p => EndpointLucky p (Fin.last (d-k)))
      intro w
      exact (StreetSplit.reindex_tests w e).2.2 _
  rw [Shuffle.by_size m _ L R l r fac hl hr]
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · simp [l,r]
  · intro a _ ha
    simp [l,ha]

theorem total_class (d i k : ℕ) (hk : k ≤ d) :
    (Shuffle.countWhere (fun p : Fin (d+2+i) → Fin (d+2) =>
      At p ⟨k,by omega⟩) : ℚ) = classSize d i k := by
  have eq := class_count_nat d (d+2+i) k hk (by omega) false
  simp only [requireEvent, Bool.false_eq_true, false_implies, and_true, Bool.false_eq_true,
    ite_false] at eq
  unfold classSize
  rw [← Nat.mul_assoc] at eq
  dsimp [gap] at eq
  exact_mod_cast eq

theorem lucky_class (d i k : ℕ) (hk : k ≤ d) :
    (Shuffle.countWhere (fun p : Fin (d+2+i) → Fin (d+2) =>
      At p ⟨k,by omega⟩ ∧ EndpointLucky p (Fin.last (d+1))) : ℚ) =
      spotRate (d-k+1) * classSize d i k := by
  have eq := class_count_nat d (d+2+i) k hk (by omega) true
  simp only [requireEvent,true_implies,ite_true] at eq
  have eq' := congrArg (fun x : ℕ => (x : ℚ)) eq
  push_cast at eq'
  dsimp only [gap] at eq'
  rw [eq',endpoint_rate (d-k) (d+2+i-k) (by omega)]
  unfold classSize
  push_cast
  ring

end FirstHole

namespace FirstHole

private def within (d : ℕ) (k : Fin (d+1)) : Fin (d+2) :=
  ⟨k.val, by omega⟩

private theorem all_or_first {d i : ℕ} (p : Fin (d+2+i) → Fin (d+2)) :
    Fills p ∨ ∃ k : Fin (d+1), At p (within d k) := by
  classical
  by_cases hf : Fills p
  · exact Or.inl hf
  right
  unfold Fills at hf
  push Not at hf
  let holes := univ.filter (fun s : Fin (d+2) => ∀ c, Greedy.execute p c ≠ some s)
  obtain ⟨s,hs⟩ := hf
  have nonempty : holes.Nonempty := ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  let h := holes.min' nonempty
  have vac := (mem_filter.mp (min'_mem holes nonempty)).2
  have earlier (t : Fin (d+2)) (ht : t < h) : ∃ c, Greedy.execute p c = some t := by
    by_contra! hno
    have inc : t ∈ holes := mem_filter.mpr ⟨mem_univ _,hno⟩
    exact ht.not_ge (min'_le holes t inc)
  have bound : h.val < d+1 := by
    by_contra! hl
    have hp (c) : p c < h := by
      exact lt_of_le_of_ne (show p c ≤ h from by
        have := (p c).isLt
        change (p c).val ≤ h.val
        omega) (no_preference_for_hole (Greedy.valid p) h vac c)
    have count := first_hole_card (Greedy.valid p) h vac earlier
    simp [hp] at count
    have := h.isLt
    omega
  exact ⟨⟨h.val,bound⟩, vac, earlier⟩

private theorem at_unique {m j : ℕ} {p : Fin m → Fin j} {h k : Fin j}
    (a : At p h) (b : At p k) : h = k := by
  rcases lt_trichotomy h k with hlt|eq|hgt
  · obtain ⟨c,hc⟩ := b.2 h hlt
    exact (a.1 c hc).elim
  · exact eq
  · obtain ⟨c,hc⟩ := a.2 k hgt
    exact (b.1 c hc).elim

/-- Restrict the disjoint first-hole partition to any event on the input words. -/
private theorem partition_event (d i : ℕ) (X : (Fin (d+2+i) → Fin (d+2)) → Prop) :
    Shuffle.countWhere (fun p => Fills p ∧ X p) +
      ∑ k : Fin (d+1), Shuffle.countWhere (fun p => At p (within d k) ∧ X p) =
        Shuffle.countWhere X := by
  classical
  let full := univ.filter (fun p => Fills p ∧ X p)
  let piece (k : Fin (d+1)) := univ.filter (fun p => At p (within d k) ∧ X p)
  have cover : univ.filter X = full ∪ univ.biUnion piece := by
    ext p
    simp only [full,piece,mem_filter,mem_univ,true_and,mem_union,mem_biUnion]
    constructor
    · intro hx
      rcases all_or_first p with hf|⟨k,hk⟩
      · exact Or.inl ⟨hf,hx⟩
      · exact Or.inr ⟨k,hk,hx⟩
    · rintro (⟨_,hx⟩|⟨_,_,hx⟩) <;> exact hx
  have disj : Disjoint full (univ.biUnion piece) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hq
    have a := (mem_filter.mp hk).2.1
    obtain ⟨c,hc⟩ := (mem_filter.mp hp).2.1 (within d k)
    exact a.1 c hc
  have paired : (↑(univ : Finset (Fin (d+1))) : Set (Fin (d+1))).PairwiseDisjoint piece := by
    intro k _ l _ hkl
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have he := at_unique (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1
    apply hkl
    exact Fin.ext (congrArg (fun z : Fin (d+2) => z.val) he)
  have cards : full.card + ∑ k, (piece k).card = (univ.filter X).card := by
    rw [cover, card_union_of_disjoint disj, card_biUnion paired]
  simpa only [full, piece, ← Shuffle.countWhere_filter] using cards

/-- Sum the word counts for full streets and least vacant positions, once
over all words and once over words with a lucky endpoint. -/
theorem holeSplit_of_fibers (d : ℕ)
    (total : ∀ (i k : ℕ) (hk : k ≤ d),
      (Shuffle.countWhere (fun p : Fin (d+2+i) → Fin (d+2) => At p ⟨k,by omega⟩) : ℚ) =
        classSize d i k)
    (lucky : ∀ (i k : ℕ) (hk : k ≤ d),
      (Shuffle.countWhere (fun p : Fin (d+2+i) → Fin (d+2) =>
        At p ⟨k,by omega⟩ ∧ EndpointLucky p (Fin.last (d+1))) : ℚ) =
        spotRate (d-k+1) * classSize d i k) : HoleSplit d := by
  intro i
  let j := d+2
  let m := d+2+i
  let E (p : Fin m → Fin j) := EndpointLucky p (Fin.last (d+1))
  have countT := partition_event d i (fun _ => True)
  simp only [and_true] at countT
  have cardT : Shuffle.countWhere (fun _ : Fin m → Fin j => True) = j^m := by
    simp [Shuffle.countWhere]
  have hn : prefixFull j m +
      ∑ k : Fin (d+1), Shuffle.countWhere (fun p : Fin m → Fin j => At p (within d k)) =
      j^m := countT.trans cardT
  have hnE : prefixLucky (d+1) m + ∑ k : Fin (d+1),
      Shuffle.countWhere (fun p : Fin m → Fin j => At p (within d k) ∧ E p) =
      prefixEndpoint (d+1) m := by
    simpa only [prefixLucky, prefixEndpoint, ← Shuffle.countWhere_filter] using partition_event d i E
  have hT := congrArg (fun n : ℕ => (n : ℚ)) hn
  have hE := congrArg (fun n : ℕ => (n : ℚ)) hnE
  push_cast at hT hE
  have htc (k : Fin (d+1)) :
      (Shuffle.countWhere (fun p : Fin m → Fin j => At p (within d k)) : ℚ) =
      classSize d i k.val := total i k.val (by omega)
  have hec (k : Fin (d+1)) :
      (Shuffle.countWhere (fun p : Fin m → Fin j => At p (within d k) ∧ E p) : ℚ) =
      spotRate (d-k.val+1) * classSize d i k.val := lucky i k.val (by omega)
  simp_rw [htc] at hT
  simp_rw [hec] at hE
  have rate : (prefixEndpoint (d+1) m : ℚ) = spotRate j * (j : ℚ)^m :=
    endpoint_rate (d+1) m (by dsimp [m]; omega)
  rw [rate] at hE
  have result := first_hole_subtraction (univ : Finset (Fin (d+1)))
    (prefixFull j m) (prefixLucky (d+1) m) ((j : ℚ)^m) (spotRate j)
    (fun k => classSize d i k.val) (fun k => spotRate (d-k.val+1)) hT hE
  exact result.trans (Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (spotRate (d-k+1) - spotRate j) * classSize d i k) (d+1))

#print axioms holeSplit_of_fibers

end FirstHole


theorem holeMass_eq (d n k : ℕ) (hn : d+2 ≤ n) (hk : k ≤ d) :
    holeMass d n k = (((k : ℚ)+1)^k * ((↑(d-k) : ℚ)+1)^(d-k) *
      n.choose k * (n-(k+1)).choose (d-k) / (2*((d : ℚ)+2))) *
      (↑(n-(d+2)+1) : ℚ)^(n-(d+2)+1) := by
  let r := n-(d+2)+1
  let u := d-k
  have hr : 0 < r := by dsimp [r]; omega
  have hm : u+r = n-(k+1) := by dsimp [u, r]; omega
  change (n.choose k : ℚ) * ((k : ℚ)+1)^k *
    (↑(∑ i ∈ range r, (i+1) * (u+1+r).choose (u+1+i+1) * (u+1)^(u+1+i+1) *
      r^(r-i-1)) : ℚ) / (2*((d : ℚ)+2)*((u : ℚ)+1)*(r : ℚ)) =
    (((k : ℚ)+1)^k * ((u : ℚ)+1)^u * n.choose k * (n-(k+1)).choose u /
      (2*((d : ℚ)+2))) * (r : ℚ)^r
  rw [hole_kernel u r hr, hm]
  push_cast
  rw [pow_succ ((u : ℚ)+1) u, pow_succ (r : ℚ) r]
  have hr' : (r : ℚ) ≠ 0 := by positivity
  have hq : (u : ℚ)+1 ≠ 0 := by positivity
  have hj : (d : ℚ)+2 ≠ 0 := by positivity
  field_simp

/-- Evaluation of all first-hole contributions implies the polynomial count
for the actual set of lucky preference words, for every street length. -/
theorem count_of_first_hole (d : ℕ) (h : FirstHoleDecomposition d) : LuckyCountIdentity d := by
  intro n hn
  have H := h n hn
  have mass : (∑ k ∈ range (d+1), holeMass d n k) =
      (correction d).eval (n : ℚ) * (↑(n-(d+2)+1) : ℚ)^(n-(d+2)+1) := by
    rw [correction_eval d n hn, sum_mul]
    apply sum_congr rfl
    intro k hk
    exact holeMass_eq d n k hn (by simpa using mem_range.mp hk)
  rw [mass] at H
  linarith

open Filter
open scoped Topology

noncomputable def realCorrection (d : ℕ) : ℝ[X] :=
  (correction d).map (Rat.castHom ℝ)

private theorem normalized_correction_limit (d : ℕ) :
    Tendsto (fun x : ℝ => (realCorrection d).eval x / (x+1)^d)
      atTop (𝓝 (leading d : ℝ)) := by
  let Q : ℝ[X] := (X + C 1)^d
  have hp : correction d ≠ 0 := by
    intro h
    have hh := correction_coeff d
    rw [h, coeff_zero] at hh
    exact (leading_pos d).ne hh
  have hdeg : (realCorrection d).degree = Q.degree := by
    rw [realCorrection, degree_map_eq_of_injective (Rat.castHom ℝ).injective,
      degree_eq_natDegree hp, correction_degree]
    simp only [Q, degree_pow, degree_X_add_C, nsmul_eq_mul, mul_one]
  have hlim := (realCorrection d).div_tendsto_atTop_leadingCoeff_div_of_degree_eq
    (Q := Q) hdeg
  have hl : (correction d).leadingCoeff = leading d := by
    simpa only [leadingCoeff, correction_degree] using correction_coeff d
  have hq : Q.leadingCoeff = 1 := by
    simp only [Q, leadingCoeff_pow, leadingCoeff_X_add_C, one_pow]
  rw [hq, div_one, realCorrection, leadingCoeff_map_of_injective (Rat.castHom ℝ).injective,
    hl] at hlim
  simpa [Q, realCorrection] using hlim

/-- Limit of the normalized closed expression, indexing street length as
`n = r + d + 1` so that the marked spot is `j = d + 2`. -/
theorem closed_probability_limit (d : ℕ) :
    Tendsto (fun r : ℕ =>
      ((d : ℝ)+3)/(2*((d : ℝ)+2)) -
        ((realCorrection d).eval ((r : ℝ)+((d : ℝ)+1)) /
          (((r : ℝ)+((d : ℝ)+1))+1)^d) /
          (1 + ((d : ℝ)+2)/(r : ℝ))^r)
      atTop (𝓝 (((d : ℝ)+3)/(2*((d : ℝ)+2)) -
        (leading d : ℝ) * Real.exp (-((d : ℝ)+2)))) := by
  have hn := (normalized_correction_limit d).comp
    (tendsto_atTop_add_const_right atTop ((d : ℝ)+1)
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hden := Real.tendsto_one_add_div_pow_exp ((d : ℝ)+2)
  rw [Real.exp_neg]
  simpa only [Function.comp_def, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using
    (tendsto_const_nhds (x := ((d : ℝ)+3)/(2*((d : ℝ)+2)))).sub
      (hn.div hden (Real.exp_ne_zero _))

/-- Ratio of the literal lucky-word count to Pollak's total, with offset
r = n - j + 1. The arbitrary value at r = 0 lies outside the valid streets. -/
noncomputable def probability (d r : ℕ) : ℝ :=
  if h : 0 < r then
    (luckyCount (r+d+1) ⟨d+1, by omega⟩ : ℝ) / ((r : ℝ)+(d : ℝ)+2)^(r+d)
  else 0

/-- The count identity implies the journal's fixed-spot limit for the
literal parking model. -/
theorem probability_limit_of_count (d : ℕ) (h : LuckyCountIdentity d) :
    Tendsto (probability d) atTop (𝓝 (((d : ℝ)+3)/(2*((d : ℝ)+2)) -
        (leading d : ℝ) * Real.exp (-((d : ℝ)+2)))) := by
  apply (closed_probability_limit d).congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hcount := h (r+d+1) (by omega)
  have hri : r+d+1-(d+2)+1 = r := by omega
  rw [hri, show r+d+1-1 = r+d by omega] at hcount
  have hm := congrArg (fun x : ℚ => (x : ℝ)) hcount
  push_cast at hm
  have heval : (((correction d).eval ((r+d+1 : ℕ) : ℚ) : ℚ) : ℝ) =
      (realCorrection d).eval ((r : ℝ)+((d : ℝ)+1)) := by
    change (Rat.castHom ℝ) _ = _
    rw [realCorrection, eval_map, ← Polynomial.eval₂_hom (Rat.castHom ℝ)]
    congr 1
    simp [add_assoc]
  push_cast at heval
  rw [heval] at hm
  have hb : (r : ℝ) + (d : ℝ) + 1 + 1 = (r : ℝ) + (d : ℝ) + 2 := by ring
  rw [hb] at hm
  rw [probability, dite_eq_left hr, hm, pow_add]
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have hx : 1 + ((d : ℝ)+2)/(r : ℝ) = ((r : ℝ)+(d : ℝ)+2)/(r : ℝ) := by
    field_simp
    ring
  rw [hx, div_pow, show (r : ℝ)+((d : ℝ)+1)+1 = (r : ℝ)+(d : ℝ)+2 by ring]
  field_simp

/-- Consequence of the combinatorial first-hole decomposition for the
probability of the marked spot in successful preference words. -/
theorem probability_limit_of_first_hole (d : ℕ) (h : FirstHoleDecomposition d) :
    Tendsto (probability d) atTop (𝓝 (((d : ℝ)+3)/(2*((d : ℝ)+2)) -
        (leading d : ℝ) * Real.exp (-((d : ℝ)+2)))) :=
  probability_limit_of_count d (count_of_first_hole d h)

/-- The conjectured count, for the one-based spot d+2 on every admissible street. -/
theorem conjecture_13_count (d : ℕ) : LuckyCountIdentity d :=
  count_of_first_hole d (decomposition_of_splits d (StreetSplit.total_split d)
    (StreetSplit.lucky_split d) (FirstHole.holeSplit_of_fibers d
      (FirstHole.total_class d) (FirstHole.lucky_class d)))

/-- The fixed-spot limiting probability and its explicit rational coefficient. -/
theorem conjecture_13_limit (d : ℕ) :
    Tendsto (probability d) atTop (𝓝 (((d : ℝ)+3)/(2*((d : ℝ)+2)) -
        (leading d : ℝ) * Real.exp (-((d : ℝ)+2)))) :=
  probability_limit_of_count d (conjecture_13_count d)

/-- Spot 1 is lucky on every successful street, including the street of one car. -/
theorem first_spot_count (n : ℕ) : luckyCount (n+1) 0 = (n+2)^n := by
  classical
  calc
    _ = Shuffle.countWhere (fun p : Fin (n+1) → Fin (n+1) => ∃ σ, Parks p σ) := by
      unfold luckyCount Shuffle.countWhere
      congr 1
      apply Finset.ext
      intro p
      simp only [mem_filter, mem_univ, true_and, first_lucky]
    _ = _ := by simpa [StreetSplit.globalTest, Nat.add_assoc] using StreetSplit.total_literal (n+1)

/-- Conjecture 13 with its rational polynomial, exact degree, positive
leading coefficient and limiting probability in a single statement. -/
theorem conjecture_13 (d : ℕ) :
    ∃ f : ℚ[X], f.natDegree = d ∧ 0 < f.leadingCoeff ∧
      (∀ (n : ℕ) (hn : d+2 ≤ n), (luckyCount n ⟨d+1,by omega⟩ : ℚ) =
        ((d : ℚ)+3)/(2*((d : ℚ)+2)) * ((n : ℚ)+1)^(n-1) -
        f.eval (n : ℚ) * (↑(n-(d+2)+1) : ℚ)^(n-(d+2)+1)) ∧
      Tendsto (probability d) atTop (𝓝 (((d : ℝ)+3)/(2*((d : ℝ)+2)) -
        (f.leadingCoeff : ℝ) * Real.exp (-((d : ℝ)+2)))) := by
  have hl : (correction d).leadingCoeff = leading d := by
    simpa only [leadingCoeff, correction_degree] using correction_coeff d
  exact ⟨correction d, correction_degree d, by rw [hl]; exact leading_pos d,
    conjecture_13_count d, by simpa only [hl] using conjecture_13_limit d⟩

#print axioms conjecture_13
#print axioms conjecture_13_count
#print axioms conjecture_13_limit
#print axioms first_spot_count
#print axioms success_iff_prefix
#print axioms lucky_iff_greedy
#print axioms parks_iff_suffix_capacity
#print axioms fills_iff_prefix_capacity
#print axioms Shuffle.count
#print axioms Circle.square_count
#print axioms Circle.cut_circle
#print axioms Circle.linear_word_count
#print axioms Circle.marked_hole_count
#print axioms count_of_first_hole
#print axioms probability_limit_of_first_hole
#print axioms probability_limit_of_count
#print axioms hole_kernel
#print axioms first_hole_subtraction
#print axioms mean_last_rate
#print axioms binomial_telescope
#print axioms closed_probability_limit
#print axioms Greedy.execute_reindex
#print axioms Greedy.valid
#print axioms ShortRun.deterministic
#print axioms Parks.restrict
#print axioms Parks.restrict_fills
#print axioms hole_barrier
#print axioms no_preference_for_hole
#print axioms first_hole_card
#print axioms luckyCount_by_outcome
#print axioms parks_unique
#print axioms first_lucky
#print axioms correction_coeff
#print axioms correction_degree
#print axioms correction_eval

end ButlerParking13
