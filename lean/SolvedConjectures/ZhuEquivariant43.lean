module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Data.Set.Card
public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto

public section

/-!
# The sign obstruction to Zhu's Conjecture 4.3

A map into a row-column grid specifies two partitions with labeled blocks.
Complex coefficient functions invariant under renaming the blocks model the
tensor product of the two permutation modules in Proposition 3.29.
-/

namespace ZhuEquivariant43

open Equiv Function

abbrev Grid (r s : ℕ) := Fin r × Fin s

/-- The sign on a grid is computed on cells, the elements being permuted. -/
theorem gridSign {r s : ℕ} (p : Perm (Fin r)) (q : Perm (Fin s)) :
    Perm.sign (p.prodCongr q) = Perm.sign p ^ s * Perm.sign q ^ r := by
  have h : p.prodCongr q =
      (Equiv.prodCongrLeft fun _ : Fin s => p) *
      (Equiv.prodCongrRight fun _ : Fin r => q) := rfl
  rw [h, map_mul, Perm.sign_prodCongrLeft, Perm.sign_prodCongrRight]
  simp

private theorem evenUnitPower (u : ℤˣ) {a : ℕ} (h : Even a) : u ^ a = 1 := by
  obtain ⟨b, hb⟩ := h
  rw [hb, ← two_mul, pow_mul, Int.units_sq, one_pow]

/-- Positive bounded row and column sizes express the block-count and cap conditions. -/
def Admissible {α : Type*} {r s : ℕ} (m : ℕ) (f : α → Grid r s) : Prop :=
  (∀ i : Fin r, (f ⁻¹' (({i} : Set (Fin r)) ×ˢ Set.univ)).ncard ∈ Set.Icc 1 m) ∧
  (∀ j : Fin s, (f ⁻¹' (Set.univ ×ˢ ({j} : Set (Fin s)))).ncard ∈ Set.Icc 1 m)

/-- Positive row and column sizes, before imposing the upper block-size cap. -/
def NonemptyBlocks {α : Type*} {r s : ℕ} (f : α → Grid r s) : Prop :=
  (∀ i : Fin r, (f ⁻¹' (({i} : Set (Fin r)) ×ˢ Set.univ)).Nonempty) ∧
  (∀ j : Fin s, (f ⁻¹' (Set.univ ×ˢ ({j} : Set (Fin s)))).Nonempty)

/-- For a simple incidence matrix, a row has at most s elements, and a column
has at most r. This accounts for the block cap in the cycle-index certificate. -/
theorem simple_cap {α : Type*} [Finite α] {r s m : ℕ} {f : α → Grid r s}
    (hf : Injective f) (nonempty : NonemptyBlocks f) (hr : r ≤ m) (hs : s ≤ m) :
    Admissible m f := by
  have bound (S : Set (Grid r s)) : (f ⁻¹' S).ncard ≤ S.ncard :=
    Set.ncard_le_ncard_of_injOn f (Set.mapsTo_preimage f S) hf.injOn
  constructor
  · intro i
    refine ⟨(Set.ncard_pos (Set.toFinite _)).mpr (nonempty.1 i), ?_⟩
    have h := bound (({i} : Set (Fin r)) ×ˢ Set.univ)
    simp only [Set.ncard_prod, Set.ncard_singleton, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin, one_mul] at h
    exact h.trans hs
  · intro j
    refine ⟨(Set.ncard_pos (Set.toFinite _)).mpr (nonempty.2 j), ?_⟩
    have h := bound (Set.univ ×ˢ ({j} : Set (Fin s)))
    simp only [Set.ncard_prod, Set.ncard_singleton, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin, mul_one] at h
    exact h.trans hr

theorem finite_witness_cap :
    (∀ f : Fin 20 → Grid 5 5, Injective f → NonemptyBlocks f → Admissible 6 f) ∧
    (∀ f : Fin 20 → Grid 6 4, Injective f → NonemptyBlocks f → Admissible 6 f) ∧
    0 < 15 ∧ 15 < 20 - ((20+6-1)/6) :=
  ⟨fun _ hf hn => simple_cap hf hn (by decide) (by decide),
   fun _ hf hn => simple_cap hf hn (by decide) (by decide), by decide⟩

private theorem admissible_comp {α β : Type*} {r s m : ℕ} (e : α ≃ β) (f : β → Grid r s) :
    Admissible m (f ∘ e) ↔ Admissible m f := by
  have h (S : Set β) : (e ⁻¹' S).ncard = S.ncard :=
    Set.ncard_preimage_of_injective_subset_range e.injective (by simp)
  simp only [Admissible, Set.preimage_comp, h]

private theorem admissible_id {r s m : ℕ} (hr : r ∈ Set.Icc 1 m) (hs : s ∈ Set.Icc 1 m) :
    Admissible m (id : Grid r s → Grid r s) := by
  simpa [Admissible, Set.ncard_prod, Nat.card_eq_fintype_card] using
    And.intro (fun _ : Fin r => hs) (fun _ : Fin s => hr)

/-- Two surjective labelings give the same unordered blocks exactly when
they differ by a permutation of the block labels. Apply this in each coordinate. -/
theorem sameBlocks_iff {α β : Type*} {u v : α → β} (hu : Surjective u) (hv : Surjective v) :
    (∀ x y, u x = u y ↔ v x = v y) ↔ ∃ p : Perm β, p ∘ u = v := by
  classical
  constructor
  · intro h
    let t (i : β) := v (surjInv hu i)
    have fac (x : α) : t (u x) = v x := (h _ _).mp (rightInverse_surjInv hu _)
    have it : Injective t := by
      intro a b hab
      have he := (h (surjInv hu a) (surjInv hu b)).mpr hab
      exact (rightInverse_surjInv hu a).symm.trans (he.trans (rightInverse_surjInv hu b))
    have st : Surjective t := by
      intro b
      obtain ⟨x, rfl⟩ := hv b
      exact ⟨u x, fac x⟩
    exact ⟨Equiv.ofBijective t ⟨it, st⟩, funext fac⟩
  · rintro ⟨p, rfl⟩ x y
    exact p.injective.eq_iff.symm

/-- Coefficients on pairs of unordered partitions, extended by zero off the allowed pairs. -/
def PairModule (α : Type*) (r s m : ℕ) : Submodule ℂ ((α → Grid r s) → ℂ) where
  carrier := {v | (∀ (f : α → Grid r s) (p : Perm (Fin r)) (q : Perm (Fin s)),
    v (p.prodCongr q ∘ f) = v f) ∧ (∀ f, ¬ Admissible m f → v f = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨fun f p q => congrArg₂ (· + ·) (hu f p q) (hv f p q),
      fun f h => by simp [hu' _ h, hv' _ h]⟩
  smul_mem' := by
    rintro c u ⟨hu, hu'⟩
    exact ⟨fun f p q => congrArg (c * ·) (hu f p q), fun f h => by simp [hu' _ h]⟩

/-- Relabel the elements of the underlying finite set. -/
def relabel {α : Type*} {r s m : ℕ} (g : Perm α) (v : PairModule α r s m) :
    PairModule α r s m :=
  ⟨fun f => v.val (f ∘ g), fun f p q => v.property.1 (f ∘ g) p q,
    fun f hf => v.property.2 _ (fun h => hf ((admissible_comp g f).mp h))⟩

noncomputable def signScalar {α : Type*} [Fintype α] [DecidableEq α] (g : Perm α) : ℂ :=
  ((Perm.sign g : ℤ) : ℂ)

def IsSign {α : Type*} [Fintype α] [DecidableEq α] {r s m : ℕ}
    (v : PairModule α r s m) : Prop :=
  ∀ g, relabel g v = signScalar g • v

private theorem sign_apply {α : Type*} [Fintype α] [DecidableEq α] {r s m : ℕ}
    {v : PairModule α r s m} (h : IsSign v) (g : Perm α) (f : α → Grid r s) :
    v.val (f ∘ g) = signScalar g * v.val f :=
  congrArg (fun w : PairModule α r s m => w.val f) (h g)

private theorem collision_swap {α β : Type*} [Fintype α] [DecidableEq α] {f : α → β}
    (h : ¬ Injective f) : ∃ g : Perm α, Perm.sign g = -1 ∧ f ∘ g = f := by
  unfold Injective at h
  push Not at h
  obtain ⟨a, b, hab, hne⟩ := h
  refine ⟨Equiv.swap a b, Perm.sign_swap hne, ?_⟩
  funext x
  by_cases ha : x = a
  · simp [ha, hab]
  by_cases hb : x = b
  · simp [hb, hab]
  simp [Equiv.swap_apply_of_ne_of_ne ha hb]

private theorem zero_of_odd {α : Type*} [Fintype α] [DecidableEq α] {r s m : ℕ}
    {v : PairModule α r s m} (hv : IsSign v) {f : α → Grid r s}
    {g : Perm α} (hg : Perm.sign g = -1) (h : v.val (f ∘ g) = v.val f) :
    v.val f = 0 := by
  have eqn := sign_apply hv g f
  rw [h] at eqn
  simp [signScalar, hg] at eqn
  linear_combination (1 / 2 : ℂ) * eqn

/-- A colliding pair of elements can be exchanged inside its common cell. -/
theorem zero_of_collision {α : Type*} [Fintype α] [DecidableEq α] {r s m : ℕ}
    {v : PairModule α r s m} (hv : IsSign v) {f : α → Grid r s} (hf : ¬ Injective f) :
    v.val f = 0 := by
  obtain ⟨g, hg, he⟩ := collision_swap hf
  exact zero_of_odd hv hg (congrArg v.val he)

private theorem two_other_rows {k : ℕ} (hk : 5 ≤ k) (h : Fin k) :
    ∃ a b : Fin k, a ≠ b ∧ h ≠ a ∧ h ≠ b := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  let c : Fin k := ⟨2, by omega⟩
  have hab : a ≠ b := fun h => (by simpa [a, b] using congrArg Fin.val h : False)
  have hac : a ≠ c := fun h => (by simpa [a, c] using congrArg Fin.val h : False)
  have hbc : b ≠ c := fun h => (by simpa [b, c] using congrArg Fin.val h : False)
  by_cases h₁ : h = a
  · exact ⟨b, c, hbc, h₁ ▸ hab, h₁ ▸ hac⟩
  by_cases h₂ : h = b
  · exact ⟨a, c, hac, h₁, h₂ ▸ hbc⟩
  exact ⟨a, b, hab, h₁, h₂⟩

/-- An injective square labeling misses one cell. Swapping two other rows gives
an odd permutation of the elements, preserving their two unordered partitions. -/
theorem square_sign_zero {α : Type*} [Fintype α] [DecidableEq α] {k m : ℕ}
    (hk : 5 ≤ k) (ho : Odd k) (hn : Fintype.card α + 1 = k * k)
    {v : PairModule α k k m} (hv : IsSign v) : v = 0 := by
  classical
  apply Subtype.ext
  funext f
  change v.val f = 0
  by_cases inj : Injective f
  · have hc : (Set.range f)ᶜ.ncard = 1 := by
      rw [Set.ncard_compl, Set.ncard_range_of_injective inj]
      simp [Nat.card_eq_fintype_card, Grid, ← hn]
    obtain ⟨hole, holeEq⟩ := Set.ncard_eq_one.mp hc
    obtain ⟨a, b, hab, ha, hb⟩ := two_other_rows hk hole.1
    let p := Equiv.swap a b
    let q : Perm (Fin k) := 1
    let t := p.prodCongr q
    have fixHole : t hole = hole := by
      exact Prod.ext (Equiv.swap_apply_of_ne_of_ne ha hb) rfl
    have rangeIff (x : Grid k k) : x ∈ Set.range f ↔ x ≠ hole := by
      have : x ∉ Set.range f ↔ x = hole := by
        change x ∈ (Set.range f)ᶜ ↔ x = hole
        simp [holeEq]
      tauto
    have stable (x : Grid k k) : t x ∈ Set.range f ↔ x ∈ Set.range f := by
      rw [rangeIff, rangeIff]
      calc
        t x ≠ hole ↔ t x ≠ t hole := by rw [fixHole]
        _ ↔ x ≠ hole := not_congr t.injective.eq_iff
    let : Fintype (Set.range f) := Subtype.fintype _
    let t' := Perm.subtypePerm t stable
    let e := Equiv.ofInjective f inj
    let g := e.symm.permCongr t'
    have gt : f ∘ g = t ∘ f := by
      funext x
      change f (e.symm (t' (e x))) = t (f x)
      exact Equiv.apply_ofInjective_symm inj (t' (e x))
    have gs : Perm.sign g = -1 := by
      have hsub : Perm.sign t' = Perm.sign t := Perm.sign_subtypePerm t stable
        (fun x hx => (rangeIff x).mpr (fun he => hx (by simpa only [he] using fixHole)))
      rw [show Perm.sign g = Perm.sign t' from Perm.sign_permCongr _ _, hsub]
      simp [t, gridSign, p, q, Perm.sign_swap hab, ho.neg_one_pow]
    exact zero_of_odd hv gs (by rw [gt]; exact v.property.1 f p q)
  · exact zero_of_collision hv inj

/-- The orientation of a full rectangle. Every nonsimple labeling gets coefficient zero. -/
noncomputable def orientation {α : Type*} [Fintype α] [DecidableEq α] (f : α → α) : ℂ :=
  open Classical in if h : Bijective f then signScalar (Equiv.ofBijective f h) else 0

private theorem orientation_perm {α : Type*} [Fintype α] [DecidableEq α] (g : Perm α) :
    orientation (g : α → α) = signScalar g := by
  unfold orientation
  rw [dite_eq_left g.bijective]
  exact congrArg signScalar (Equiv.ext fun _ => rfl)

private theorem orientation_zero {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hf : ¬ Bijective f) : orientation f = 0 := by
  unfold orientation
  rw [dite_eq_right hf]

private theorem orientation_comp {α : Type*} [Fintype α] [DecidableEq α] (f : α → α) (g : Perm α) :
    orientation (f ∘ g) = signScalar g * orientation f := by
  classical
  by_cases hf : Bijective f
  · let e := Equiv.ofBijective f hf
    change orientation (⇑(g.trans e)) = signScalar g * orientation (⇑e)
    rw [orientation_perm, orientation_perm]
    simp [signScalar, Perm.sign_trans, mul_comm]
  · have hfg : ¬ Bijective (f ∘ g) := fun h => hf ((Bijective.of_comp_iff _ g.bijective).mp h)
    rw [orientation_zero _ hfg, orientation_zero _ hf, mul_zero]

private theorem orientation_post {α : Type*} [Fintype α] [DecidableEq α] (f : α → α)
    (g : Perm α) (hg : Perm.sign g = 1) : orientation (g ∘ f) = orientation f := by
  classical
  by_cases hf : Bijective f
  · let e := Equiv.ofBijective f hf
    change orientation (⇑(e.trans g)) = orientation (⇑e)
    rw [orientation_perm, orientation_perm]
    simp [signScalar, Perm.sign_trans, hg]
  · have hgf : ¬ Bijective (g ∘ f) := fun h => hf ((g.bijective.of_comp_iff' _).mp h)
    rw [orientation_zero _ hgf, orientation_zero _ hf]

noncomputable def fullVector {r s m : ℕ} (er : Even r) (es : Even s)
    (hr : r ∈ Set.Icc 1 m) (hs : s ∈ Set.Icc 1 m) : PairModule (Grid r s) r s m := by
  classical
  refine ⟨orientation, fun f p q => orientation_post _ _ ?_, fun f hf => ?_⟩
  · simp [gridSign, evenUnitPower _ er, evenUnitPower _ es]
  · have h : ¬ Bijective f := by
      intro h
      exact hf ((admissible_comp (Equiv.ofBijective f h) id).mpr (admissible_id hr hs))
    exact orientation_zero _ h

private theorem fullVector_id {r s m : ℕ} (er : Even r) (es : Even s)
    (hr : r ∈ Set.Icc 1 m) (hs : s ∈ Set.Icc 1 m) :
    (fullVector er es hr hs).val id = 1 := by
  change orientation (⇑(1 : Perm (Grid r s))) = 1
  rw [orientation_perm (1 : Perm (Grid r s))]
  simp [signScalar]

theorem fullVector_isSign {r s m : ℕ} (er : Even r) (es : Even s)
    (hr : r ∈ Set.Icc 1 m) (hs : s ∈ Set.Icc 1 m) : IsSign (fullVector er es hr hs) := by
  intro g
  apply Subtype.ext
  funext f
  exact orientation_comp f g

/-- The full-rectangle sign line has a unique coefficient once its value at the
identity labeling is specified. This also accounts for all nonsimple labelings. -/
theorem full_sign_line {r s m : ℕ} (er : Even r) (es : Even s)
    (hr : r ∈ Set.Icc 1 m) (hs : s ∈ Set.Icc 1 m)
    {v : PairModule (Grid r s) r s m} (hv : IsSign v) :
    v = v.val id • fullVector er es hr hs := by
  classical
  apply Subtype.ext
  funext f
  change v.val f = v.val id * orientation f
  by_cases hf : Bijective f
  · let g := Equiv.ofBijective f hf
    have he := sign_apply hv g id
    change v.val f = signScalar g * v.val id at he
    change v.val f = v.val id * orientation (⇑g)
    rw [he, orientation_perm, mul_comm]
  · have hi : ¬ Injective f := fun h => hf ((Finite.injective_iff_bijective).mp h)
    rw [zero_of_collision hv hi]
    rw [orientation_zero _ hf, mul_zero]

/-- An injection commuting with every simultaneous permutation of the elements. -/
def EquivariantInjection (α : Type*) (r s u v m : ℕ) : Prop :=
  ∃ T : PairModule α r s m →ₗ[ℂ] PairModule α u v m,
    Injective T ∧ ∀ (g : Perm α) w, T (relabel g w) = relabel g (T w)

private theorem rectangle_size {k : ℕ} (hk : 5 ≤ k) : (k+1)*(k-1)+1 = k*k := by
  cases k with
  | zero => omega
  | succ t => simp only [Nat.succ_sub_one]; ring

/-- Failure of the proposed injection for every odd k ≥ 5, at every allowed cap m ≥ k+1. -/
theorem family_no_injection {k m : ℕ} (hk : 5 ≤ k) (ho : Odd k) (hm : k+1 ≤ m) :
    ¬ EquivariantInjection (Grid (k+1) (k-1)) (k+1) (k-1) k k m := by
  have he₁ : Even (k+1) := by obtain ⟨a, ha⟩ := ho; exact ⟨a+1, by omega⟩
  have he₂ : Even (k-1) := by obtain ⟨a, ha⟩ := ho; exact ⟨a, by omega⟩
  have hr : k+1 ∈ Set.Icc 1 m := ⟨by omega, hm⟩
  have hs : k-1 ∈ Set.Icc 1 m := ⟨by omega, by omega⟩
  let w := fullVector he₁ he₂ hr hs
  have hw : IsSign w := fullVector_isSign he₁ he₂ hr hs
  rintro ⟨T, hT, eqv⟩
  have him : IsSign (T w) := fun g => by rw [← eqv, hw g, map_smul]
  have hc : Fintype.card (Grid (k+1) (k-1)) + 1 = k*k := by
    simp only [Grid, Fintype.card_prod, Fintype.card_fin]
    exact rectangle_size hk
  have hz : w = 0 := hT ((square_sign_zero hk ho hc him).trans T.map_zero.symm)
  have bad := congrArg (fun z : PairModule (Grid (k+1) (k-1)) (k+1) (k-1) m => z.val id) hz
  change (fullVector he₁ he₂ hr hs).val id = 0 at bad
  simp only [fullVector_id, one_ne_zero] at bad

/-- The degree n-k lies strictly inside the grading for every cap in the family. -/
theorem family_parameters {k m : ℕ} (hk : 5 ≤ k) (hm : k+1 ≤ m) :
    let n := k^2-1
    let d := n-k
    9 ≤ n ∧ Fintype.card (Grid (k+1) (k-1)) = n ∧
      0 < d ∧ d < n - ((n+m-1)/m) ∧
      n-(d-1) = k+1 ∧ n-d = k ∧ n-(d+1) = k-1 := by
  dsimp only
  have h₁ : k-1+1=k := by omega
  have h₂ : (k+1)*(k-1)+1=k^2 := by simpa only [pow_two] using rectangle_size hk
  have h₃ : (k+1)*(k-1)=k^2-1 := by omega
  have h₄ : (k-1)*(k+1) ≤ (k-1)*m := Nat.mul_le_mul_left _ hm
  have h₅ : (k^2-1+m-1)/m < k := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    have he : (k-1)*m+m=k*m := by
      rw [← Nat.succ_mul]
      exact congrArg (· * m) (show (k-1).succ=k by omega)
    rw [Nat.mul_comm] at h₄
    omega
  have hl : 9+k ≤ k^2 := by nlinarith [Nat.mul_le_mul_right k hk]
  simp only [Grid, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Zhu's interior-degree injection condition after Proposition 3.29,
on a finite ground set of size n. -/
def EquivariantLogConcave (α : Type*) [Fintype α] (m : ℕ) : Prop :=
  let n := Fintype.card α
  ∀ d, 0 < d → d < n - ((n+m-1)/m) →
    EquivariantInjection α (n-(d-1)) (n-(d+1)) (n-d) (n-d) m

theorem family_not_log_concave {k m : ℕ} (hk : 5 ≤ k) (ho : Odd k) (hm : k+1 ≤ m) :
    ¬ EquivariantLogConcave (Grid (k+1) (k-1)) m := by
  obtain ⟨_, hc, hd, hi, hl, hm', hr⟩ := family_parameters hk hm
  intro H
  unfold EquivariantLogConcave at H
  dsimp only at H
  rw [hc] at H
  apply family_no_injection hk ho hm
  simpa only [hl, hm', hr] using H (k^2-1-k) hd hi

/-! ## Complementary hole sets -/

/-- Independent row and column permutations carry the holes of U to those of V. -/
def HoleTransport {r s : ℕ} (U V : Finset (Grid r s)) (p : Perm (Fin r)) (q : Perm (Fin s)) :
    Prop := ∀ x, x ∈ U ↔ p.prodCongr q x ∈ V

def holeSetoid (r s : ℕ) : Setoid (Finset (Grid r s)) where
  r U V := ∃ p q, HoleTransport U V p q
  iseqv := {
    refl := fun _ => ⟨1, 1, fun _ => Iff.rfl⟩
    symm := by
      rintro U V ⟨p, q, h⟩
      refine ⟨p.symm, q.symm, fun x => ?_⟩
      have hu := (h ((p.prodCongr q).symm x)).symm
      rw [Equiv.apply_symm_apply] at hu
      exact hu
    trans := by
      rintro U V W ⟨p, q, h⟩ ⟨a, b, h'⟩
      exact ⟨p.trans a, q.trans b, fun x => (h x).trans (h' _)⟩ }

abbrev HoleOrbit (r s : ℕ) := Quotient (holeSetoid r s)

def HoleAdmissible {r s : ℕ} (n m : ℕ) (U : Finset (Grid r s)) : Prop :=
  Uᶜ.card = n ∧
    (∀ i : Fin r, (Uᶜ.filter (fun x => x.1 = i)).card ∈ Set.Icc 1 m) ∧
    (∀ j : Fin s, (Uᶜ.filter (fun x => x.2 = j)).card ∈ Set.Icc 1 m)

def occupiedPerm {r s : ℕ} (U : Finset (Grid r s)) (p : Perm (Fin r)) (q : Perm (Fin s))
    (h : HoleTransport U U p q) : Perm {x : Grid r s // x ∉ U} :=
  Perm.subtypePerm (p.prodCongr q) (fun x => (not_congr (h x)).symm)

def holePerm {r s : ℕ} (U : Finset (Grid r s)) (p : Perm (Fin r)) (q : Perm (Fin s))
    (h : HoleTransport U U p q) : Perm {x : Grid r s // x ∈ U} :=
  Perm.subtypePerm (p.prodCongr q) (fun x => (h x).symm)

/-- The full-grid sign is the product of the signs of its two invariant subsets. -/
theorem occupied_sign_via_holes {r s : ℕ} (U : Finset (Grid r s)) (p : Perm (Fin r))
    (q : Perm (Fin s)) (h : HoleTransport U U p q) :
    Perm.sign (occupiedPerm U p q h) =
      Perm.sign p ^ s * Perm.sign q ^ r * Perm.sign (holePerm U p q h) := by
  let a := holePerm U p q h
  let b := occupiedPerm U p q h
  have he := Perm.sign_eq_sign_of_equiv (Equiv.sumCongr a b) (p.prodCongr q)
    (Equiv.sumCompl (fun x : Grid r s => x ∈ U)) (fun x => by cases x <;> rfl)
  rw [Perm.sign_sumCongr, gridSign] at he
  change Perm.sign b = _ * Perm.sign a
  rw [← he, mul_comm (Perm.sign a) (Perm.sign b), mul_assoc, Int.units_mul_self, mul_one]

def HoleEven {r s : ℕ} (U : Finset (Grid r s)) : Prop :=
  ∀ p q (h : HoleTransport U U p q), Perm.sign (occupiedPerm U p q h) = 1

abbrev GoodHoleOrbit (n m r s : ℕ) :=
  {o : HoleOrbit r s // HoleAdmissible n m o.out ∧ HoleEven o.out}

/-- The zero entries of the labeled incidence matrix. -/
def holes {α : Type*} [Fintype α] {r s : ℕ} (f : α → Grid r s) : Finset (Grid r s) :=
  (Finset.univ.image f)ᶜ

private theorem not_mem_holes {α : Type*} [Fintype α] {r s : ℕ} (f : α → Grid r s)
    (x : Grid r s) : x ∉ holes f ↔ ∃ a, f a = x := by
  classical
  simp [holes]

/-- A simple labeling gives a bijection with its occupied cells. -/
noncomputable def occupiedEquiv {α : Type*} [Fintype α] {r s : ℕ} (f : α → Grid r s)
    (hf : Injective f) : α ≃ {x : Grid r s // x ∉ holes f} :=
  Equiv.ofBijective (fun a => ⟨f a, (not_mem_holes f _).mpr ⟨a, rfl⟩⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), fun ⟨x,hx⟩ => by
      obtain ⟨a, rfl⟩ := (not_mem_holes f x).mp hx
      exact ⟨a, rfl⟩⟩

private theorem occupied_card {r s : ℕ} (U : Finset (Grid r s)) :
    Fintype.card {x : Grid r s // x ∉ U} = Uᶜ.card :=
  Fintype.card_of_finset' (p := {x : Grid r s | x ∉ U}) Uᶜ (fun _ => Finset.mem_compl)

private theorem filtered_occupied {α : Type*} [Fintype α] {r s : ℕ} (f : α → Grid r s)
    (hf : Injective f) (P : Grid r s → Prop) [DecidablePred P] :
    (f ⁻¹' {x | P x}).ncard = ((holes f)ᶜ.filter P).card := by
  classical
  have eqset : f '' (f ⁻¹' {x | P x}) = (((holes f)ᶜ.filter P : Finset (Grid r s)) : Set _) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_compl, not_mem_holes]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, ha⟩
    · rintro ⟨⟨a, rfl⟩, ha⟩
      exact ⟨a, ha, rfl⟩
  rw [← Set.ncard_image_of_injective _ hf, eqset, Set.ncard_coe_finset]

theorem hole_admissible_iff {α : Type*} [Fintype α] {r s m : ℕ} {f : α → Grid r s}
    (hf : Injective f) : HoleAdmissible (Fintype.card α) m (holes f) ↔ Admissible m f := by
  have hc : (holes f)ᶜ.card = Fintype.card α :=
    (occupied_card _).symm.trans (Fintype.card_congr (occupiedEquiv f hf)).symm
  unfold HoleAdmissible Admissible
  simp only [hc, true_and]
  have hr (i : Fin r) : ({i} : Set (Fin r)) ×ˢ (Set.univ : Set (Fin s)) =
      {x : Grid r s | x.1 = i} := by ext x; simp
  have hs (j : Fin s) : (Set.univ : Set (Fin r)) ×ˢ ({j} : Set (Fin s)) =
      {x : Grid r s | x.2 = j} := by ext x; simp
  simp only [hr, hs, filtered_occupied f hf]

/-- Restriction of a transport to occupied cells. -/
def occupiedTransport {r s : ℕ} {U V : Finset (Grid r s)} {p : Perm (Fin r)} {q : Perm (Fin s)}
    (h : HoleTransport U V p q) : {x : Grid r s // x ∉ U} ≃ {x : Grid r s // x ∉ V} :=
  (p.prodCongr q).subtypeEquiv (fun x => not_congr (h x))

/-- An occupied-cell relabeling induces the same row-column transport on holes. -/
theorem holes_of_transport {α : Type*} [Fintype α] {r s : ℕ} {f f' : α → Grid r s}
    {p : Perm (Fin r)} {q : Perm (Fin s)} {g : Perm α}
    (h : (p.prodCongr q) ∘ f ∘ g = f') : HoleTransport (holes f) (holes f') p q := by
  classical
  intro x
  apply not_iff_not.mp
  rw [not_mem_holes, not_mem_holes]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨g.symm a, ?_⟩
    simpa [Function.comp_def] using (congrFun h (g.symm a)).symm
  · rintro ⟨a, ha⟩
    exact ⟨g a, (p.prodCongr q).injective ((congrFun h a).trans ha)⟩

/-- Every matching of the occupied cells of simple labelings lifts uniquely
to a relabeling of the underlying elements. -/
noncomputable def liftTransport {α : Type*} [Fintype α] {r s : ℕ} {f f' : α → Grid r s}
    (hf : Injective f) (hf' : Injective f') {p : Perm (Fin r)} {q : Perm (Fin s)}
    (h : HoleTransport (holes f) (holes f') p q) : Perm α :=
  ((occupiedEquiv f hf).trans (occupiedTransport h)).trans (occupiedEquiv f' hf').symm

theorem liftTransport_spec {α : Type*} [Fintype α] {r s : ℕ} {f f' : α → Grid r s}
    (hf : Injective f) (hf' : Injective f') {p : Perm (Fin r)} {q : Perm (Fin s)}
    (h : HoleTransport (holes f) (holes f') p q) (a : α) :
    f' (liftTransport hf hf' h a) = (p.prodCongr q) (f a) :=
  congrArg Subtype.val ((occupiedEquiv f' hf').apply_symm_apply
    ((occupiedTransport h) (occupiedEquiv f hf a)))

theorem transported_labels_iff {α : Type*} [Fintype α] {r s : ℕ} {f f' : α → Grid r s}
    (hf : Injective f) (hf' : Injective f') {p : Perm (Fin r)} {q : Perm (Fin s)} :
    (∃ g : Perm α, (p.prodCongr q) ∘ f ∘ g = f') ↔ HoleTransport (holes f) (holes f') p q := by
  constructor
  · rintro ⟨g, h⟩
    exact holes_of_transport h
  · intro h
    let t := liftTransport hf hf' h
    refine ⟨t.symm, funext fun a => ?_⟩
    have he := (liftTransport_spec hf hf' h (t.symm a)).symm
    change (p.prodCongr q) (f (t.symm a)) = f' (t (t.symm a)) at he
    rw [Equiv.apply_symm_apply] at he
    change (p.prodCongr q) (f (t.symm a)) = f' a
    exact he

/-- Kernel signs for a relabeling and its induced occupied-cell permutation agree. -/
theorem label_sign_eq_occupied {α : Type*} [Fintype α] [DecidableEq α] {r s : ℕ}
    {f : α → Grid r s} (hf : Injective f) {p : Perm (Fin r)} {q : Perm (Fin s)} {g : Perm α}
    (h : (p.prodCongr q) ∘ f ∘ g = f) (ht : HoleTransport (holes f) (holes f) p q) :
    Perm.sign g = Perm.sign (occupiedPerm (holes f) p q ht) := by
  have he : Perm.sign g.symm = Perm.sign (occupiedPerm (holes f) p q ht) :=
    Perm.sign_eq_sign_of_equiv _ _ (occupiedEquiv f hf) (fun a => Subtype.ext <| by
      change f (g.symm a) = (p.prodCongr q) (f a)
      have h' := congrFun h (g.symm a)
      change (p.prodCongr q) (f (g (g.symm a))) = f (g.symm a) at h'
      rw [Equiv.apply_symm_apply] at h'
      exact h'.symm)
  simpa using he

-- END HOLE BRIDGE

/-! ## The finite witness

The signed Burnside numerator for subsets of cells groups row and column
permutations by cycle type. An a-cycle times a b-cycle has gcd(a,b) cycles of
length lcm(a,b). A cycle of length l has sign (-1)^(l-1). We extract the
coefficient in the *holes*, multiplying by the sign of the full grid.
-/

/-- The inner sum in the signed orbit count. A single odd element pairs off
the positive and negative terms by left multiplication. -/
theorem stabilizer_sign_sum {H : Type*} [Group H] [Fintype H] (χ : H →* ℤˣ) :
    ((∀ h, χ h = 1) → (∑ h : H, (χ h : ℤ)) = Fintype.card H) ∧
    ((∃ h, χ h = -1) → (∑ h : H, (χ h : ℤ)) = 0) := by
  constructor
  · intro he
    simp [he]
  · rintro ⟨t, ht⟩
    have he := Equiv.sum_comp (Equiv.mulLeft t) (fun h : H => (χ h : ℤ))
    change (∑ h : H, (χ (t*h) : ℤ)) = ∑ h : H, (χ h : ℤ) at he
    simp only [map_mul, ht, Units.val_neg,
      neg_one_mul, Finset.sum_neg_distrib] at he
    omega

/-- Enumerate the partitions of n by multiplicities of parts up to b. -/
def cycleTypes : ℕ → ℕ → List (List ℕ)
  | 0, n => if n = 0 then [[]] else []
  | b+1, n => (List.range (n / (b+1) + 1)).flatMap fun a =>
      (cycleTypes b (n - a*(b+1))).map (List.replicate a (b+1) ++ ·)

def classSize (n : ℕ) (parts : List ℕ) : ℕ :=
  n.factorial / ((parts.dedup.map fun j =>
    j ^ parts.count j * (parts.count j).factorial).prod)

def cellCycles (p q : List ℕ) : List ℕ :=
  p.flatMap fun a => q.flatMap fun b => List.replicate (a.gcd b) (a.lcm b)

/-- Coefficient of t^h in the product of (1 + (-1)^(l-1) t^l) over cycles. -/
def signedCoefficient : List ℕ → ℕ → ℤ
  | [], h => if h = 0 then 1 else 0
  | l :: ls, h =>
      signedCoefficient ls h + if l ≤ h then
        (-1 : ℤ) ^ (l-1) * signedCoefficient ls (h-l) else 0

/-- Restricted sign for a choice of cycles of the requisite total length. -/
def holeWeight (h : ℕ) (S : List ℕ) : ℤ :=
  if S.sum = h then (S.map fun l => (-1 : ℤ) ^ (l-1)).prod else 0

/-- The coefficient recursion counts all choices of whole cell cycles for the
holes, weighted by their induced permutation signs. Repeated lengths correspond
to distinguishable cycles, so each positional sublist is counted. -/
theorem signedCoefficient_sublists (L : List ℕ) (h : ℕ) :
    signedCoefficient L h = (L.sublists'.map (holeWeight h)).sum := by
  induction L generalizing h with
  | nil => simp [signedCoefficient, holeWeight, eq_comm]
  | cons l L ih =>
    rw [signedCoefficient, List.sublists'_cons, List.map_append, List.sum_append, ih]
    congr 1
    simp only [List.map_map, Function.comp_def]
    by_cases hl : l ≤ h
    · rw [ite_eq_left hl, ih]
      have wt (S : List ℕ) :
          holeWeight h (l::S) = (-1 : ℤ)^(l-1) * holeWeight (h-l) S := by
        have iff : l+S.sum=h ↔ S.sum=h-l := by omega
        simp only [holeWeight, List.sum_cons, List.map_cons, List.prod_cons, iff]
        split <;> simp_all
      simp only [wt, List.sum_map_mul_left]
    · rw [ite_eq_right hl]
      have wt (S : List ℕ) : holeWeight h (l::S) = 0 := by
        unfold holeWeight
        split
        · rename_i he
          simp only [List.sum_cons] at he
          omega
        · rfl
      simp [wt]

def signedGridNumerator (r s n : ℕ) : ℤ :=
  if n > r*s then 0 else
  ((cycleTypes r r).map fun p =>
    ((cycleTypes s s).map fun q =>
      let cycles := cellCycles p q
      (classSize r p : ℤ) * classSize s q *
        (-1 : ℤ) ^ (r*s - cycles.length) *
        signedCoefficient cycles (r*s-n)).sum).sum

/-- Signed Burnside count allowing empty rows and columns. -/
def paddedCount (r s n : ℕ) : ℤ :=
  signedGridNumerator r s n / (r.factorial * s.factorial : ℕ)

/-- The second difference removes orbits with an empty row or column.
The cap is automatic when m ≥ max(r,s) because contributing cells are simple. -/
def exactCount (r s n : ℕ) : ℤ :=
  paddedCount r s n - paddedCount (r-1) s n -
    paddedCount r (s-1) n + paddedCount (r-1) (s-1) n

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem finite_cycle_index_numerators :
    signedGridNumerator 5 5 20 = 14400 ∧ signedGridNumerator 6 4 20 = 69120 ∧
    signedGridNumerator 4 5 20 = 0 ∧ signedGridNumerator 5 4 20 = 0 := by
  decide

theorem finite_cycle_index_values : exactCount 5 5 20 = 1 ∧ exactCount 6 4 20 = 4 := by
  obtain ⟨h55, h64, h45, h54⟩ := finite_cycle_index_numerators
  have h44 : signedGridNumerator 4 4 20 = 0 := rfl
  have h63 : signedGridNumerator 6 3 20 = 0 := rfl
  have h53 : signedGridNumerator 5 3 20 = 0 := rfl
  change (paddedCount 5 5 20 - paddedCount 4 5 20 - paddedCount 5 4 20 +
    paddedCount 4 4 20 = 1) ∧ (paddedCount 6 4 20 - paddedCount 5 4 20 -
    paddedCount 6 3 20 + paddedCount 5 3 20 = 4)
  simp only [paddedCount, h55, h64, h45, h54, h44, h63, h53]
  decide

theorem finite_deficit :
    exactCount (20-15) (20-15) 20 -
      exactCount (20-(15-1)) (20-(15+1)) 20 = -3 := by
  change exactCount 5 5 20 - exactCount 6 4 20 = -3
  rw [finite_cycle_index_values.1, finite_cycle_index_values.2]
  decide

#print axioms simple_cap
#print axioms finite_witness_cap
#print axioms sameBlocks_iff
#print axioms gridSign
#print axioms zero_of_collision
#print axioms square_sign_zero
#print axioms fullVector_isSign
#print axioms full_sign_line
#print axioms family_parameters
#print axioms family_no_injection
#print axioms family_not_log_concave
#print axioms signedCoefficient_sublists
#print axioms stabilizer_sign_sum
#print axioms finite_cycle_index_numerators
#print axioms finite_cycle_index_values
#print axioms finite_deficit

-- Labeling orbit coordinates
/-! ## Coordinates on the sign subspace

A labeling can be transported by relabeling its elements and renaming the
row and column blocks. Its coefficient changes by the sign of the element
permutation. The value at an orbit representative is therefore free exactly
when the representative is admissible and every stabilizing transport is even.
-/

/-- A transport from f to f' with specified permutation of the elements. -/
def LabelTransport {α : Type*} {r s : ℕ} (f f' : α → Grid r s) (g : Perm α) : Prop :=
  ∃ (p : Perm (Fin r)) (q : Perm (Fin s)), p.prodCongr q ∘ f ∘ g = f'

namespace LabelTransport

variable {α : Type*} {r s : ℕ} {f f' f'' : α → Grid r s} {g h : Perm α}

theorem refl (f : α → Grid r s) : LabelTransport f f 1 := ⟨1,1,rfl⟩

theorem symm (t : LabelTransport f f' g) : LabelTransport f' f g.symm := by
  obtain ⟨p,q,rfl⟩ := t
  refine ⟨p.symm,q.symm,?_⟩
  funext x
  change (p.prodCongr q).symm ((p.prodCongr q) (f (g (g.symm x)))) = f x
  rw [g.apply_symm_apply,(p.prodCongr q).symm_apply_apply]

theorem trans (t : LabelTransport f f' g) (u : LabelTransport f' f'' h) :
    LabelTransport f f'' (h.trans g) := by
  obtain ⟨p,q,rfl⟩ := t
  obtain ⟨p',q',rfl⟩ := u
  exact ⟨p.trans p',q.trans q',rfl⟩

end LabelTransport

def labelSetoid (α : Type*) (r s : ℕ) : Setoid (α → Grid r s) where
  r f f' := ∃ g, LabelTransport f f' g
  iseqv := ⟨fun f => ⟨1,.refl f⟩, fun ⟨g,t⟩ => ⟨g.symm,t.symm⟩,
    fun ⟨g,t⟩ ⟨h,u⟩ => ⟨h.trans g,t.trans u⟩⟩

abbrev LabelOrbit (α : Type*) (r s : ℕ) := Quotient (labelSetoid α r s)

def EvenLabelStabilizer {α : Type*} [Fintype α] [DecidableEq α] {r s : ℕ}
    (f : α → Grid r s) : Prop := ∀ g, LabelTransport f f g → Perm.sign g = 1

abbrev ContributingOrbit (α : Type*) [Fintype α] [DecidableEq α] (r s m : ℕ) :=
  {o : LabelOrbit α r s // Admissible m o.out ∧ EvenLabelStabilizer o.out}

section OrbitCoordinates

variable {α : Type*} [Fintype α] [DecidableEq α] {r s m : ℕ}

omit [Fintype α] [DecidableEq α] in
private theorem rename_admissible {f : α → Grid r s} (hf : Admissible m f)
    (p : Perm (Fin r)) (q : Perm (Fin s)) : Admissible m ((p.prodCongr q) ∘ f) := by
  constructor
  · intro i
    have eq : ((p.prodCongr q) ∘ f) ⁻¹' (({i} : Set (Fin r)) ×ˢ Set.univ) =
        f ⁻¹' (({p.symm i} : Set (Fin r)) ×ˢ Set.univ) := by
      ext x
      change (p (f x).1 = i ∧ True) ↔ ((f x).1 = p.symm i ∧ True)
      simp only [and_true,p.eq_symm_apply]
    rw [eq]
    exact hf.1 _
  · intro j
    have eq : ((p.prodCongr q) ∘ f) ⁻¹' (Set.univ ×ˢ ({j} : Set (Fin s))) =
        f ⁻¹' (Set.univ ×ˢ ({q.symm j} : Set (Fin s))) := by
      ext x
      change (True ∧ q (f x).2 = j) ↔ (True ∧ (f x).2 = q.symm j)
      simp only [true_and,q.eq_symm_apply]
    rw [eq]
    exact hf.2 _

omit [Fintype α] [DecidableEq α] in
theorem admissible_transport {f f' : α → Grid r s} {g : Perm α} (t : LabelTransport f f' g) :
    Admissible m f ↔ Admissible m f' := by
  have go {a b : α → Grid r s} {e : Perm α} (tr : LabelTransport a b e)
      (ha : Admissible m a) : Admissible m b := by
    obtain ⟨p,q,rfl⟩ := tr
    exact (admissible_comp e ((p.prodCongr q) ∘ a)).mpr (rename_admissible ha p q)
  exact ⟨go t,go t.symm⟩

theorem evenStabilizer_transport {f f' : α → Grid r s} {g : Perm α} (t : LabelTransport f f' g) :
    EvenLabelStabilizer f ↔ EvenLabelStabilizer f' := by
  have go {a b : α → Grid r s} {e : Perm α} (tr : LabelTransport a b e)
      (ha : EvenLabelStabilizer a) : EvenLabelStabilizer b := by
    intro h hb
    have hh := ha _ ((tr.trans hb).trans tr.symm)
    rcases Int.units_eq_one_or (Perm.sign e) with he | he <;>
      simpa [Perm.sign_trans,Perm.sign_symm,he] using hh
  exact ⟨go t,go t.symm⟩

private theorem unique_transport_sign {f f' : α → Grid r s} (hf : EvenLabelStabilizer f)
    {g h : Perm α} (t : LabelTransport f f' g) (u : LabelTransport f f' h) :
    Perm.sign g = Perm.sign h := by
  have hh := hf _ (t.trans u.symm)
  rw [Perm.sign_trans,Perm.sign_symm] at hh
  rcases Int.units_eq_one_or (Perm.sign g) with hg | hg <;>
    rcases Int.units_eq_one_or (Perm.sign h) with hh' | hh' <;> simp_all

/-- The subspace of coefficients on which every element permutation acts by sign. -/
def signSpace (α : Type*) [Fintype α] [DecidableEq α] (r s m : ℕ) :
    Submodule ℂ (PairModule α r s m) where
  carrier := {v | IsSign v}
  zero_mem' := by
    intro g
    apply Subtype.ext
    funext f
    change (0 : ℂ) = signScalar g * 0
    simp
  add_mem' := by
    intro a b ha hb g
    apply Subtype.ext
    funext f
    change a.val (f ∘ g) + b.val (f ∘ g) = signScalar g * (a.val f + b.val f)
    rw [sign_apply ha,sign_apply hb,mul_add]
  smul_mem' := by
    intro c a ha g
    apply Subtype.ext
    funext f
    change c * a.val (f ∘ g) = signScalar g * (c * a.val f)
    rw [sign_apply ha,mul_left_comm]

private theorem transport_coeff {v : PairModule α r s m} (hv : IsSign v)
    {f f' : α → Grid r s} {g : Perm α} (t : LabelTransport f f' g) :
    v.val f' = signScalar g * v.val f := by
  obtain ⟨p,q,rfl⟩ := t
  exact (v.property.1 (f ∘ g) p q).trans (sign_apply hv g f)

private theorem zero_bad_rep {v : PairModule α r s m} (hv : IsSign v) {f : α → Grid r s}
    (bad : ¬ (Admissible m f ∧ EvenLabelStabilizer f)) : v.val f = 0 := by
  classical
  by_cases hf : Admissible m f
  · have he : ¬ EvenLabelStabilizer f := fun h => bad ⟨hf,h⟩
    unfold EvenLabelStabilizer at he
    push Not at he
    obtain ⟨g,t,odd⟩ := he
    have eqn := transport_coeff hv t
    have sign := (Int.units_eq_one_or (Perm.sign g)).resolve_left odd
    simp [signScalar,sign] at eqn
    linear_combination (1 / 2 : ℂ) * eqn
  · exact v.property.2 f hf

private abbrev orbitOf (f : α → Grid r s) : LabelOrbit α r s := Quotient.mk _ f

omit [Fintype α] [DecidableEq α] in
private theorem from_rep (f : α → Grid r s) : ∃ g, LabelTransport (orbitOf f).out f g := by
  exact Quotient.exact (Quotient.out_eq (orbitOf f))

private noncomputable def transportElement (f : α → Grid r s) : Perm α :=
  (from_rep f).choose

omit [Fintype α] [DecidableEq α] in
private theorem transportElement_spec (f : α → Grid r s) :
    LabelTransport (orbitOf f).out f (transportElement f) := (from_rep f).choose_spec

private noncomputable def extendCoeff (a : ContributingOrbit α r s m → ℂ) (f : α → Grid r s) :
    ℂ := open Classical in
  if h : Admissible m (orbitOf f).out ∧ EvenLabelStabilizer (orbitOf f).out then
    signScalar (transportElement f) * a ⟨orbitOf f,h⟩ else 0

/-- Changing the transport from the chosen representative preserves a coefficient. -/
private theorem extend_at (a : ContributingOrbit α r s m → ℂ) (o : LabelOrbit α r s)
    {f : α → Grid r s} {g : Perm α} (t : LabelTransport o.out f g) :
    extendCoeff a f = open Classical in
      if h : Admissible m o.out ∧ EvenLabelStabilizer o.out then signScalar g * a ⟨o,h⟩ else 0 := by
  classical
  have eq : orbitOf f = o :=
    ((Quotient.sound (s := labelSetoid α r s) ⟨g,t⟩).symm.trans (Quotient.out_eq o))
  subst o
  unfold extendCoeff
  split
  · rename_i h
    have same := unique_transport_sign h.2 (transportElement_spec f) t
    simp [signScalar,same]
  · rfl

private theorem extend_transport (a : ContributingOrbit α r s m → ℂ)
    {f f' : α → Grid r s} {g : Perm α} (t : LabelTransport f f' g) :
    extendCoeff a f' = signScalar g * extendCoeff a f := by
  classical
  let u := transportElement_spec f
  rw [extend_at a (orbitOf f) (u.trans t),extend_at a (orbitOf f) u]
  split
  · simp [signScalar,Perm.sign_trans,mul_assoc,mul_comm]
  · simp

private noncomputable def extendSign (a : ContributingOrbit α r s m → ℂ) :
    signSpace α r s m := by
  classical
  let v : PairModule α r s m :=
    ⟨extendCoeff a, fun f p q => by
      have t : LabelTransport f ((p.prodCongr q) ∘ f) 1 := ⟨p,q,rfl⟩
      simpa [signScalar] using extend_transport a t,
    fun f hf => by
      have h := transportElement_spec f
      have hn : ¬ Admissible m (orbitOf f).out :=
        fun good => hf ((admissible_transport h).mp good)
      simp [extendCoeff,hn]⟩
  refine ⟨v,fun g => ?_⟩
  apply Subtype.ext
  funext f
  exact extend_transport a (g := g) (f := f) (f' := f ∘ g) ⟨1,1,rfl⟩

/-- Evaluation at one representative of each admissible orbit with even stabilizer. -/
noncomputable def signSpaceEquiv (α : Type*) [Fintype α] [DecidableEq α] (r s m : ℕ) :
    signSpace α r s m ≃ₗ[ℂ] (ContributingOrbit α r s m → ℂ) where
  toFun v o := v.val.val o.val.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := extendSign
  left_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    funext f
    change extendCoeff (fun o => v.val.val o.val.out) f = v.val.val f
    have t := transportElement_spec f
    rw [extend_at _ (orbitOf f) t,transport_coeff v.property t]
    split
    · rfl
    · rename_i bad
      rw [zero_bad_rep v.property bad,mul_zero]
  right_inv a := by
    funext o
    change extendCoeff a o.val.out = a o
    rw [extend_at a o.val (.refl o.val.out)]
    simp [o.property,signScalar]

/-- Actual dimension of the sign submodule, expressed as a finite orbit count. -/
theorem finrank_signSpace (α : Type*) [Fintype α] [DecidableEq α] (r s m : ℕ) :
    Module.finrank ℂ (signSpace α r s m) = Nat.card (ContributingOrbit α r s m) := by
  exact Module.finrank_eq_nat_card_basis (Module.Basis.ofEquivFun (signSpaceEquiv α r s m))

/-- Equivariant injections restrict to injective maps between the sign subspaces. -/
theorem signRank_le_of_injection {u v : ℕ} (h : EquivariantInjection α r s u v m) :
    Module.finrank ℂ (signSpace α r s m) ≤ Module.finrank ℂ (signSpace α u v m) := by
  classical
  obtain ⟨T,hinj,equiv⟩ := h
  let L : signSpace α r s m →ₗ[ℂ] signSpace α u v m :=
    (T.domRestrict (signSpace α r s m)).codRestrict (signSpace α u v m) (by
      intro w g
      change relabel g (T w.val) = signScalar g • T w.val
      rw [← equiv,w.property g,map_smul])
  have injective : Injective L := fun x y hxy =>
    Subtype.ext (hinj (congrArg Subtype.val hxy))
  let := Fintype.ofFinite (ContributingOrbit α u v m)
  let := Module.Finite.equiv (signSpaceEquiv α u v m).symm
  exact LinearMap.finrank_le_finrank_of_injective injective

end OrbitCoordinates

#print axioms admissible_transport
#print axioms evenStabilizer_transport
#print axioms signSpaceEquiv
#print axioms finrank_signSpace
#print axioms signRank_le_of_injection
-- End labeling orbit coordinates

-- Occupied labelings and good hole orbits

theorem evenLabel_injective {α : Type*} [Fintype α] [DecidableEq α] {r s : ℕ}
    {f : α → Grid r s} (he : EvenLabelStabilizer f) : Injective f := by
  by_contra hn
  obtain ⟨g, odd, fix⟩ := collision_swap hn
  have hg := he g ⟨1, 1, fix⟩
  have eq := congrArg (fun z : ℤˣ => (z : ℤ)) (odd.symm.trans hg)
  norm_num at eq

theorem evenLabel_iff_hole_even {α : Type*} [Fintype α] [DecidableEq α] {r s : ℕ}
    {f : α → Grid r s} (hf : Injective f) : EvenLabelStabilizer f ↔ HoleEven (holes f) := by
  constructor
  · intro ev p q ht
    obtain ⟨g, hg⟩ := (transported_labels_iff hf hf).mpr ht
    exact (label_sign_eq_occupied hf hg ht).symm.trans (ev g ⟨p, q, hg⟩)
  · rintro ev g ⟨p, q, hg⟩
    exact (label_sign_eq_occupied hf hg (holes_of_transport hg)).trans
      (ev _ _ (holes_of_transport hg))

private theorem realizes_holes {α : Type*} [Fintype α] {r s : ℕ} (U : Finset (Grid r s))
    (hc : Fintype.card α = Uᶜ.card) : ∃ f : α → Grid r s, Injective f ∧ holes f = U := by
  classical
  let e : α ≃ {x : Grid r s // x ∉ U} :=
    Fintype.equivOfCardEq (hc.trans (occupied_card U).symm)
  let f : α → Grid r s := fun a => (e a).val
  refine ⟨f, Subtype.val_injective.comp e.injective, ?_⟩
  ext x
  apply not_iff_not.mp
  rw [not_mem_holes]
  constructor
  · rintro ⟨a, rfl⟩
    exact (e a).property
  · intro hx
    exact ⟨e.symm ⟨x,hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

/-- Admissibility and stabilizer parity depend only on the unlabeled hole set. -/
theorem holeGood_congr {r s n m : ℕ} {U V : Finset (Grid r s)} {p : Perm (Fin r)}
    {q : Perm (Fin s)} (h : HoleTransport U V p q) :
    (HoleAdmissible n m U ∧ HoleEven U) ↔ (HoleAdmissible n m V ∧ HoleEven V) := by
  classical
  have cEq : Uᶜ.card = Vᶜ.card := (occupied_card U).symm.trans
    ((Fintype.card_congr (occupiedTransport h)).trans (occupied_card V))
  by_cases hn : Uᶜ.card = n
  · obtain ⟨f, hf, hU⟩ := realizes_holes (α := Fin n) U ((Fintype.card_fin n).trans hn.symm)
    obtain ⟨f', hf', hV⟩ := realizes_holes (α := Fin n) V
      ((Fintype.card_fin n).trans (hn.symm.trans cEq))
    subst U
    subst V
    obtain ⟨g, hg⟩ := (transported_labels_iff hf hf').mpr h
    have tr : LabelTransport f f' g := ⟨p,q,hg⟩
    have au := hole_admissible_iff (m := m) hf
    have av := hole_admissible_iff (m := m) hf'
    simp only [Fintype.card_fin] at au av
    exact and_congr (au.trans ((admissible_transport tr).trans av.symm))
      ((evenLabel_iff_hole_even hf).symm.trans
        ((evenStabilizer_transport tr).trans (evenLabel_iff_hole_even hf')))
  · have hn' : Vᶜ.card ≠ n := fun e => hn (cEq.trans e)
    simp [HoleAdmissible, hn, hn']

noncomputable def goodHoleOf {α : Type*} [Fintype α] [DecidableEq α] {r s m : ℕ}
    (x : ContributingOrbit α r s m) : GoodHoleOrbit (Fintype.card α) m r s := by
  let U := holes x.val.out
  let o := Quotient.mk (holeSetoid r s) U
  refine ⟨o, ?_⟩
  have ht : ∃ p q, HoleTransport o.out U p q := Quotient.exact (Quotient.out_eq o)
  obtain ⟨p,q,h⟩ := ht
  have hi := evenLabel_injective x.property.2
  exact (holeGood_congr h).mpr
    ⟨(hole_admissible_iff hi).mpr x.property.1, (evenLabel_iff_hole_even hi).mp x.property.2⟩

/-- Passing to the complement of the occupied cells gives all contributing
hole orbits exactly once. Counting either side gives the same multiplicity. -/
noncomputable def contributingEquivHoles (α : Type*) [Fintype α] [DecidableEq α] (r s m : ℕ) :
    ContributingOrbit α r s m ≃ GoodHoleOrbit (Fintype.card α) m r s := by
  classical
  apply Equiv.ofBijective goodHoleOf
  constructor
  · intro x y he
    have eq : Quotient.mk (holeSetoid r s) (holes x.val.out) =
        Quotient.mk (holeSetoid r s) (holes y.val.out) := congrArg Subtype.val he
    obtain ⟨p, q, ht⟩ := Quotient.exact eq
    obtain ⟨g, hg⟩ := (transported_labels_iff (evenLabel_injective x.property.2)
      (evenLabel_injective y.property.2)).mpr ht
    apply Subtype.ext
    exact (Quotient.out_eq x.val).symm.trans
      ((Quotient.sound (s := labelSetoid α r s) ⟨g,p,q,hg⟩).trans (Quotient.out_eq y.val))
  · intro y
    obtain ⟨f, hf, hy⟩ := realizes_holes (α := α) y.val.out y.property.1.1.symm
    have good : HoleAdmissible (Fintype.card α) m (holes f) ∧ HoleEven (holes f) := by
      rw [hy]
      exact y.property
    have ha := (hole_admissible_iff hf).mp good.1
    have hev := (evenLabel_iff_hole_even hf).mpr good.2
    let o := Quotient.mk (labelSetoid α r s) f
    have tr : ∃ g, LabelTransport o.out f g := Quotient.exact (Quotient.out_eq o)
    obtain ⟨g, tr⟩ := tr
    let x : ContributingOrbit α r s m := ⟨o, (admissible_transport tr).mpr ha,
      (evenStabilizer_transport tr).mpr hev⟩
    refine ⟨x, Subtype.ext ?_⟩
    change Quotient.mk (holeSetoid r s) (holes o.out) = y.val
    obtain ⟨p,q,eq⟩ := tr
    have he : Quotient.mk (holeSetoid r s) (holes o.out) =
        Quotient.mk (holeSetoid r s) (holes f) :=
      Quotient.sound ⟨p,q,holes_of_transport eq⟩
    rw [hy] at he
    exact he.trans (Quotient.out_eq y.val)

theorem finrank_signSpace_holes (α : Type*) [Fintype α] [DecidableEq α] (r s m : ℕ) :
    Module.finrank ℂ (signSpace α r s m) = Nat.card (GoodHoleOrbit (Fintype.card α) m r s) :=
  (finrank_signSpace α r s m).trans (Nat.card_congr (contributingEquivHoles α r s m))

#print axioms occupied_sign_via_holes
#print axioms holeGood_congr
#print axioms contributingEquivHoles
#print axioms finrank_signSpace_holes
-- End occupied labelings and good hole orbits


set_option Elab.async false

-- Finite hole atlas
/- For each number of holes, extend representatives of the previous size by
one cell. Every entry certifies an explicit row and column relabeling. -/
namespace FiniteWitness

/-- Decode a missing-cell mask in row-major order. -/
def holesOf (r s bits : ℕ) : Finset (Grid r s) :=
  Finset.univ.filter (fun x => bits.testBit (x.1.val * s + x.2.val))

private def bitAt {r s : ℕ} (bits : ℕ) (x : Grid r s) : Bool :=
  bits.testBit (x.1.val * s + x.2.val)

private theorem mem_holesOf {r s bits : ℕ} (x : Grid r s) :
    x ∈ holesOf r s bits ↔ bitAt bits x := by simp [holesOf, bitAt]

/-- An axis table stores the image of each index in a three-bit digit. -/
private def axisMap (n code : ℕ) (i : Fin n) : Fin n :=
  ⟨((code >>> (3*i.val)) % 8) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def gridMap {r s : ℕ} (a b : ℕ) (x : Grid r s) : Grid r s :=
  (axisMap r a x.1, axisMap s b x.2)

private def injTest (n a : ℕ) := ∀ i j : Fin n, axisMap n a i = axisMap n a j → i = j
private instance (n a : ℕ) : Decidable (injTest n a) := by unfold injTest; infer_instance

private noncomputable def axisEquiv (n a : ℕ) (h : injTest n a) : Perm (Fin n) :=
  Equiv.ofBijective (axisMap n a) (Finite.injective_iff_bijective.mp h)

private def stepOK (r s : ℕ) (old next : List ℕ) (witness : List (List ℕ)) : Prop :=
  ∀ i : Fin old.length, ∀ x : Grid r s, bitAt old[i] x = false →
    let ev := ((witness[i.val]?.getD [])[x.1.val*s+x.2.val]?).getD 0
    let a := ev % 262144
    let b := ev / 262144 % 262144
    let j := ev / 68719476736
    j < next.length ∧ injTest r a ∧ injTest s b ∧
      ∀ y : Grid r s, (y = x ∨ bitAt old[i] y = true) ↔
        bitAt (next[j]?.getD 0) (gridMap a b y) = true

private instance (r s : ℕ) (o n : List ℕ) (w : List (List ℕ)) :
    Decidable (stepOK r s o n w) := by unfold stepOK; infer_instance

/-- A finite Boolean traversal keeps large orbit certificates inexpensive to check. -/
private def allIndices {n : ℕ} (f : Fin n → Bool) : Bool := (List.finRange n).all f

private theorem allIndices_iff {n : ℕ} {f : Fin n → Bool} :
    allIndices f = true ↔ ∀ i, f i = true := by
  simp only [allIndices, List.all_eq_true, List.mem_finRange, true_implies]

private def allCells {r s : ℕ} (f : Grid r s → Bool) : Bool :=
  allIndices fun i => allIndices fun j => f (i,j)

private theorem allCells_iff {r s : ℕ} {f : Grid r s → Bool} :
    allCells f = true ↔ ∀ x, f x = true := by
  simp only [allCells, allIndices_iff, Prod.forall]

private def axisCheck (n a : ℕ) :=
  allIndices fun i => allIndices fun j => decide (axisMap n a i = axisMap n a j → i = j)

private theorem axisCheck_iff (n a : ℕ) : axisCheck n a = true ↔ injTest n a := by
  simp only [axisCheck, allIndices_iff, decide_eq_true_eq, injTest]

/-- Axis permutations ordered by usage in the two coverage certificates. -/
private def axisTables : ℕ → List ℕ
  | 4 => [1672, 1665, 720, 1553, 1616, 209, 1224, 1602, 1217, 1546]
  | 5 => [18056, 18049, 18000, 17937, 6352, 17104, 16593, 2257, 10440, 17608, 14472, 10433, 17601, 16922, 14416, 16474, 17986, 17475, 17496, 14402, 16523, 16537, 17090, 17419, 17433, 17930, 14465]
  | 6 => [181896, 181889, 181777, 22737, 166097, 180433, 181840, 55504, 170192, 180944, 88264, 174280, 181448, 120968, 178312, 181826, 88257, 120898, 120912, 174273, 178242, 178256, 181441, 181770]
  | _ => []

private def axisTableOK (n : ℕ) : Bool := (axisTables n).all (axisCheck n)

private theorem lookup_axis {n a : ℕ} (hk : axisTableOK n = true)
    (ha : a ∈ axisTables n) : injTest n a :=
  (axisCheck_iff n a).mp (List.all_eq_true.mp hk a ha)

private theorem table_4 : axisTableOK 4 = true := by decide +kernel

private theorem table_5 : axisTableOK 5 = true := by decide +kernel

private theorem table_6 : axisTableOK 6 = true := by decide +kernel

private def stepCheck (r s : ℕ) (old next : List ℕ) (w : List (List ℕ)) : Bool :=
  allIndices fun (i : Fin old.length) =>
    let mask := old[i]
    let row := w[i.val]?.getD []
    allCells fun (x : Grid r s) =>
      if bitAt mask x then true else
        let wire := row[x.1.val*s+x.2.val]?.getD 0
        let a := wire % 262144
        let b := wire / 262144 % 262144
        let j := wire / 68719476736
        let target := next[j]?.getD 0
        decide (j < next.length) && (decide (a ∈ axisTables r) && (decide (b ∈ axisTables s) &&
          allCells fun y => decide ((y = x ∨ bitAt mask y = true) ↔
            bitAt target (gridMap a b y) = true)))

private theorem stepOK_of_check {r s : ℕ} {old next : List ℕ} {w : List (List ℕ)}
    (hr : axisTableOK r = true) (hs : axisTableOK s = true)
    (h : stepCheck r s old next w = true) : stepOK r s old next w := by
  intro i x fresh
  unfold stepCheck at h
  have hx := allCells_iff.mp (allIndices_iff.mp h i) x
  simp only [fresh, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq,
    allCells_iff] at hx
  exact ⟨hx.1,lookup_axis hr hx.2.1,lookup_axis hs hx.2.2.1,hx.2.2.2⟩

private def Covers (r s k : ℕ) (codes : List ℕ) : Prop :=
  ∀ U : Finset (Grid r s), U.card = k →
    ∃ i : Fin codes.length, (holeSetoid r s).r U (holesOf r s codes[i])

private theorem covers_zero (r s : ℕ) : Covers r s 0 [0] := by
  intro U hu
  have e := Finset.card_eq_zero.mp hu
  subst U
  refine ⟨0,1,1,?_⟩
  intro x
  simp [holesOf]

private theorem covers_succ {r s k : ℕ} {old next : List ℕ} {w : List (List ℕ)}
    (previous : Covers r s k old) (ok : stepOK r s old next w) : Covers r s (k+1) next := by
  classical
  intro U hu
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  have count : (U.erase v).card = k := by rw [Finset.card_erase_of_mem hv]; omega
  obtain ⟨i,p,q,maps⟩ := previous (U.erase v) count
  let x := p.prodCongr q v
  have fresh : bitAt old[i] x = false := by
    by_contra! hn
    have hv' := (maps v).mpr ((mem_holesOf x).mpr (by simpa using hn))
    simp at hv'
  obtain ⟨hj,ha,hb,eq⟩ := ok i x fresh
  let ev := ((w[i.val]?.getD [])[x.1.val*s+x.2.val]?).getD 0
  let a := ev % 262144
  let b := ev / 262144 % 262144
  let j : Fin next.length := ⟨ev/68719476736,hj⟩
  refine ⟨j, (holeSetoid r s).trans (b := insert x (holesOf r s old[i])) ?_ ?_⟩
  · refine ⟨p,q,?_⟩
    intro y
    rw [← Finset.insert_erase hv, Finset.mem_insert, Finset.mem_insert]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr ((maps y).mp h)
    · rintro (h | h)
      · exact Or.inl ((p.prodCongr q).injective h)
      · exact Or.inr ((maps y).mpr h)
  · refine ⟨axisEquiv r a ha,axisEquiv s b hb,?_⟩
    intro y
    rw [Finset.mem_insert,mem_holesOf,mem_holesOf]
    obtain ⟨row,col⟩ := y
    change ((row,col) = x ∨ bitAt old[i] (row,col) = true) ↔
      bitAt next[ev/68719476736] (gridMap a b (row,col)) = true
    simpa only [List.getElem?_eq_getElem hj,Option.getD_some] using eq (row,col)
private instance {n m r s : ℕ} {U : Finset (Grid r s)} :
    Decidable (HoleAdmissible n m U) := by unfold HoleAdmissible; infer_instance

private instance {r s : ℕ} {U V : Finset (Grid r s)} {p : Perm (Fin r)} {q : Perm (Fin s)} :
    Decidable (HoleTransport U V p q) := by unfold HoleTransport; infer_instance

/-- An inadmissible grid, or a stabilizer with negative sign on its occupied cells. -/
private noncomputable def reject (n m r s mask wire : ℕ) : Bool :=
  let U := holesOf r s mask
  let a := wire % 262144
  let b := wire / 262144
  if ¬ HoleAdmissible n m U then true else
    if ha : injTest r a then
      if hb : injTest s b then
        let p := axisEquiv _ _ ha
        let q := axisEquiv _ _ hb
        if ht : HoleTransport U U p q then
          decide (Perm.sign p ^ s * Perm.sign q ^ r * Perm.sign (holePerm U p q ht) ≠ 1)
        else false
      else false
    else false

private theorem reject_sound {n m r s mask wire : ℕ} (bad : reject n m r s mask wire = true) :
    ¬(HoleAdmissible n m (holesOf r s mask) ∧ HoleEven (holesOf r s mask)) := by
  rintro ⟨allowed,even⟩
  unfold reject at bad
  dsimp only at bad
  split at bad
  · contradiction
  split at bad <;> try contradiction
  split at bad <;> try contradiction
  split at bad <;> try contradiction
  rename_i ht
  have positive := even _ _ ht
  rw [occupied_sign_via_holes] at positive
  exact (of_decide_eq_true bad) positive

/-- Axis support sizes distinguish the four rectangular winners. -/
private def supportShape {r s : ℕ} (U : Finset (Grid r s)) :=
  ((U.image Prod.fst).card, (U.image Prod.snd).card)

private theorem support_congr {r s : ℕ} {U V : Finset (Grid r s)}
    {p : Perm (Fin r)} {q : Perm (Fin s)} (h : HoleTransport U V p q) :
    supportShape U = supportShape V := by
  have eqU : U.image (p.prodCongr q) = V := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact (h y).mp hy
    · intro hx
      let y := (p.prodCongr q).symm x
      have hy : p.prodCongr q y = x := (p.prodCongr q).apply_symm_apply x
      exact Finset.mem_image.mpr ⟨y,(h y).mpr (hy ▸ hx),hy⟩
  have h₁ : (U.image (p.prodCongr q)).image Prod.fst = (U.image Prod.fst).image p := by
    rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    rintro ⟨i,j⟩ _
    rfl
  have h₂ : (U.image (p.prodCongr q)).image Prod.snd = (U.image Prod.snd).image q := by
    rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    rintro ⟨i,j⟩ _
    rfl
  simp only [supportShape, ← eqU, h₁, h₂, Finset.card_image_of_injective _ p.injective,
    Finset.card_image_of_injective _ q.injective]

private theorem quotient_good {n m r s : ℕ} {U V : Finset (Grid r s)}
    (e : (Quotient.mk (holeSetoid r s) U) = Quotient.mk _ V) :
    (HoleAdmissible n m U ∧ HoleEven U) ↔ (HoleAdmissible n m V ∧ HoleEven V) := by
  obtain ⟨p,q,h⟩ := Quotient.exact e
  exact holeGood_congr h

private theorem count_good {n m r s k : ℕ} {all winners : List ℕ}
    (size : r*s = n+k) (covers : Covers r s k all)
    (eliminate : ∀ i : Fin all.length, all[i] ∈ winners ∨
        ¬(HoleAdmissible n m (holesOf r s all[i]) ∧ HoleEven (holesOf r s all[i])))
    (good : ∀ i : Fin winners.length, HoleAdmissible n m (holesOf r s winners[i]) ∧
      HoleEven (holesOf r s winners[i]))
    (distinct : Function.Injective (fun i : Fin winners.length =>
      supportShape (holesOf r s winners[i]))) :
    Nat.card (GoodHoleOrbit n m r s) = winners.length := by
  classical
  let f (i : Fin winners.length) : GoodHoleOrbit n m r s :=
    ⟨Quotient.mk _ (holesOf r s winners[i]), (quotient_good (Quotient.out_eq _)).mpr (good i)⟩
  have inj : Function.Injective f := by
    intro i j hh
    have same : Quotient.mk (holeSetoid r s) (holesOf r s winners[i]) =
        Quotient.mk _ (holesOf r s winners[j]) := congrArg Subtype.val hh
    obtain ⟨p,q,h⟩ := Quotient.exact same
    exact distinct (support_congr h)
  have surj : Function.Surjective f := by
    rintro ⟨o,ho⟩
    have hfull := Finset.card_add_card_compl o.out
    have hadm := ho.1.1
    have ncard : Fintype.card (Grid r s) = r*s := by simp [Grid]
    have hk : o.out.card = k := by omega
    obtain ⟨i,h⟩ := covers o.out hk
    have eqo : Quotient.mk (holeSetoid r s) (holesOf r s all[i]) = o :=
      (Quotient.sound h).symm.trans (Quotient.out_eq o)
    have goodi := (quotient_good (Quotient.sound h)).mp ho
    have hm := (eliminate i).resolve_right (fun hn => hn goodi)
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hm
    refine ⟨⟨j,hj⟩,Subtype.ext ?_⟩
    change Quotient.mk _ (holesOf r s winners[j]) = o
    rwa [eq]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm.trans (Nat.card_fin _)
private def square0 : List ℕ := [0]

private def square1 : List ℕ := [1]

private def squareLinks1 : List (List ℕ) := [
  [4733290120, 4731455112, 4702094984, 4349773448, 591677064, 4733290113, 4731455105, 4702094977, 4349773441, 591677057, 4733290001, 4731454993, 4702094865, 4349773329, 591676945, 4733288657, 4731453649, 4702093521, 4349771985, 591675601, 4733274321, 4731439313, 4702079185, 4349757649, 591661265]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem squareStep1 : stepOK 5 5 square0 square1 squareLinks1 := by
  apply stepOK_of_check table_5 table_5
  decide +kernel

private def square2 : List ℕ := [3, 33, 34]

private def squareLinks2 : List (List ℕ) := [
  [0, 4733290120, 4718610056, 4483729032, 1665156744, 73452766856, 142172243585, 142157563521, 141922682497, 139104110209, 73452766800, 142172243473, 142157563409, 141922682385, 139104110097, 73452765904, 142172242129, 142157562065, 141922681041, 139104108753, 73452755152, 142172227793, 142157547729, 141922666705, 139104094417]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem squareStep2 : stepOK 5 5 square1 square2 squareLinks2 := by
  apply stepOK_of_check table_5 table_5
  decide +kernel

private def square3 : List ℕ := [7, 35, 38, 1057, 1058, 1092]

private def squareLinks3 : List (List ℕ) := [
  [0, 0, 4733290120, 4615849608, 2736801416, 73452766856, 73450931848, 142141048456, 141788726920, 138030630536, 73452766800, 73450931792, 142141048400, 141788726864, 138030630480, 73452765904, 73450930896, 142141047504, 141788725968, 138030629584, 73452755152, 73450920144, 142141036752, 141788715216, 138030618832],
  [0, 73452766856, 73438086792, 73203205768, 70384633480, 0, 73452766849, 73438086785, 73203205761, 70384633473, 210891720328, 279611196945, 279596516881, 279361635857, 276543063569, 210891719880, 279611195601, 279596515537, 279361634513, 276543062225, 210891712712, 279611181265, 279596501201, 279361620177, 276543047889],
  [73452766856, 0, 142172243592, 142054803080, 140175754888, 0, 73450931841, 142170408577, 142052968065, 140173919873, 279611197064, 279609362049, 348330673681, 348213233169, 346334184977, 279611196616, 279609361601, 348330672337, 348213231825, 346334183633, 279611189448, 279609354433, 348330658001, 348213217489, 346334169297]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem squareStep3 : stepOK 5 5 square2 square3 squareLinks3 := by
  apply stepOK_of_check table_5 table_5
  decide +kernel

private def square4 : List ℕ := [15, 39, 46, 99, 101, 108, 1059, 1062, 1091, 1093, 1100, 33825, 33826, 33858, 33860, 34952]

private def squareLinks4 : List (List ℕ) := [
  [0, 0, 0, 4733290120, 3793766024, 73452766856, 73450931848, 73421571720, 141788726920, 138030630536, 73452766800, 73450931792, 73421571664, 141788726864, 138030630480, 73452765904, 73450930896, 73421570768, 141788725968, 138030629584, 73452755152, 73450920144, 73421560016, 141788715216, 138030618832],
  [0, 0, 73452766856, 73335326344, 71456278152, 0, 210891720328, 279611197057, 279493756545, 277614708353, 417050150536, 554489103952, 623193900624, 622959019600, 620140447312, 417050150088, 554489103056, 623193899728, 622959018704, 620140446416, 417050142920, 554489092304, 623193888976, 622959007952, 620140435664],
  [73452766856, 0, 0, 142172243592, 141232719496, 0, 279609362056, 279580001928, 348081112712, 345262540424, 485769627272, 623206745736, 623177385608, 691678496336, 688859924048, 485769626824, 623206745288, 623177385160, 691678495440, 688859923152, 485769619656, 623206738120, 623177377992, 691678484688, 688859912400],
  [0, 417050150536, 417035470472, 416800589448, 413982017160, 0, 417050150529, 417035470465, 416800589441, 413982017153, 0, 417050150417, 417035470353, 416800589329, 413982017041, 760647534216, 829367009489, 829352329425, 829117448401, 826298876113, 760647530632, 829366995153, 829352315089, 829117434065, 826298861777],
  [417050150536, 0, 485769627272, 485652186760, 483773138568, 0, 554489104001, 623208580737, 623091140225, 621212092033, 0, 554489103889, 623208580625, 623091140113, 621212091921, 829367010952, 898086486736, 966805962961, 966688522449, 964809474257, 829367007368, 898086475984, 966805948625, 966688508113, 964809459921],
  [623208580744, 623206745680, 0, 691928057480, 690988533384, 623193900673, 0, 623177385538, 691913377409, 690973853313, 0, 623190230545, 623175550474, 691909707281, 690970183185, 966805964424, 966804129360, 966774769218, 1035525439697, 1034585915601, 966805960840, 966804125776, 966774765634, 1035525425361, 1034585901265]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem squareStep4 : stepOK 5 5 square3 square4 squareLinks4 := by
  apply stepOK_of_check table_5 table_5
  decide +kernel

private def square5 : List ℕ := [31, 47, 62, 103, 109, 124, 1063, 1070, 1095, 1101, 1116, 1123, 1125, 1126, 1132, 1222, 1226, 1240, 33827, 33830, 33859, 33861, 33862, 33868, 34916, 34953, 34968, 1082401, 1082402, 1082434, 1082436, 1083460, 1083528, 1118480]

private def squareLinks5 : List (List ℕ) := [
  [0, 0, 0, 0, 4733290120, 73452766856, 73450931848, 73421571720, 73069250184, 138030630536, 73452766800, 73450931792, 73421571664, 73069250128, 138030630480, 73452765904, 73450930896, 73421570768, 73069249232, 138030629584, 73452755152, 73450920144, 73421560016, 73069238480, 138030618832],
  [0, 0, 0, 73452766856, 72513242760, 0, 210891720328, 210877040264, 279361635976, 276543063688, 417050150536, 554489103952, 554474423888, 622959019600, 620140447312, 417050150088, 554489103056, 554474422992, 622959018704, 620140446416, 417050142920, 554489092304, 554474412240, 622959007952, 620140435664],
  [73452766856, 0, 0, 0, 142172243592, 0, 279609362056, 279580001928, 279227680392, 345262540424, 485769627272, 623206745736, 623177385608, 622825064072, 688859924048, 485769626824, 623206745288, 623177385160, 622825063624, 688859923152, 485769619656, 623206738120, 623177377992, 622825056456, 688859912400],
  [0, 0, 210891720328, 210774279816, 208895231624, 0, 0, 210891720321, 210774279809, 208895231617, 760647534216, 760645699208, 1035494246024, 1035141924488, 1031383828104, 760647533768, 760645698760, 1035494245576, 1035141924040, 1031383827656, 760647526600, 760645691592, 1035494238408, 1035141916872, 1031383820488],
  [0, 210891720328, 0, 279611197064, 278671672968, 0, 0, 210877040257, 279596516993, 278656992897, 829367010952, 898084652680, 898055292545, 1103861401224, 1100103304840, 829367010504, 898084652232, 898055292097, 1103861400776, 1100103304392, 829367003336, 898084645064, 898055284929, 1103861393608, 1100103297224],
  [279611197064, 279609362056, 0, 0, 348330673800, 0, 0, 279313925761, 279196485249, 348033402497, 966805964424, 966804129416, 966508693121, 966391252609, 1168822781576, 966805963976, 966804128968, 966508692673, 966391252161, 1168822781128, 966805956808, 966804121800, 966508685505, 966391244993, 1168822773960],
  [0, 0, 417050150536, 416932710024, 415053661832, 0, 760647534216, 829367010945, 829249570433, 827370522241, 0, 760647534160, 829367010833, 829249570321, 827370522129, 1241683871368, 1379122823888, 1447827620560, 1447592739536, 1444774167248, 1241683867784, 1379122813136, 1447827609808, 1447592728784, 1444774156496],
  [417050150536, 0, 0, 485769627272, 484830103176, 0, 898086487688, 898071807624, 966556403336, 963737831048, 0, 898086487632, 898071807568, 966556403280, 963737830992, 1310403348104, 1516561777360, 1516547097296, 1585031693008, 1582213120720, 1310403344520, 1516561766608, 1516547086544, 1585031682256, 1582213109968],
  [0, 0, 554489104008, 554371663496, 552492615304, 760647534216, 0, 898086487681, 897969047169, 896089998977, 0, 760645699152, 898084652561, 897967212049, 896088163857, 1379122824840, 1379120989776, 1654000730321, 1653883289809, 1652004241617, 1379122821256, 1379120986192, 1654000715985, 1653883275473, 1652004227281],
  [0, 554489104008, 0, 623208580744, 622269056648, 829367010952, 0, 898071807617, 966791284353, 965851760257, 0, 898084652624, 1035523606096, 1104243082769, 1103303558673, 1447842301576, 1516559943248, 1653986051265, 1722602767056, 1720723718864, 1447842297992, 1516559939664, 1653986044097, 1722602756304, 1720723708112],
  [623208580744, 623206745680, 0, 0, 691928057480, 966805964424, 0, 1104230237832, 1103995356808, 1170967905928, 0, 966804129360, 1104226567760, 1103991686736, 1170966070864, 1585281255048, 1585279419984, 1722689013384, 1722336691848, 1789443195600, 1585281251464, 1585279416400, 1722689009800, 1722336688264, 1789443184848],
  [0, 1241683871368, 1241669191304, 1241434310280, 1238615737992, 0, 1241683871361, 1241669191297, 1241434310273, 1238615737985, 0, 1241683871249, 1241669191185, 1241434310161, 1238615737873, 0, 1241683869905, 1241669189841, 1241434308817, 1238615736529, 1860159161992, 1928878622929, 1928863942865, 1928629061841, 1925810489553],
  [1241683871368, 0, 1310403348104, 1310285907592, 1308406859400, 0, 1379122824833, 1447842301569, 1447724861057, 1445845812865, 0, 1379122824721, 1447842301457, 1447724860945, 1445845812753, 0, 1379122823377, 1447842300113, 1447724859601, 1445845811409, 1928878638728, 1997598103760, 2066317576401, 2066200135889, 2064321087697],
  [1379122824840, 0, 1516561778312, 1516444337800, 1514565289608, 1379122824833, 0, 1516561778305, 1516444337793, 1514565289601, 0, 1379120988698, 1516559942170, 1516442501658, 1514563453466, 0, 1379120988250, 1516559941722, 1516442501210, 1514563453018, 1997598115464, 1997596279322, 2135037053137, 2134919612625, 2133040564433],
  [1447842301576, 1516561778312, 0, 1585281255048, 1584341730952, 1447827621505, 0, 1516547098241, 1585266574977, 1584327050881, 0, 1654000731728, 1653986051650, 1722720208401, 1721780684305, 0, 1654000730832, 1653986050754, 1722720207057, 1721780682961, 2066317592200, 2135037061320, 2135022381249, 2203756529873, 2202817005777],
  [1722720208520, 1722718373064, 1722689012824, 0, 1791439685256, 1722602768001, 1722600932545, 0, 1722336691267, 1791322244737, 1722573407761, 0, 1722556892185, 1722322011147, 1791292884497, 0, 1722567901393, 1722553221273, 1722318340235, 1791287378129, 2203756545672, 2203754710216, 2203725349976, 2203373028419, 2272476006609]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem squareStep5 : stepOK 5 5 square4 square5 squareLinks5 := by
  apply stepOK_of_check table_5 table_5
  decide +kernel

private theorem square_covers : Covers 5 5 5 square5 :=
  (covers_succ (covers_succ (covers_succ (covers_succ (covers_succ (covers_zero _ _) squareStep1) squareStep2) squareStep3) squareStep4) squareStep5)

#print axioms square_covers

private def rect0 : List ℕ := [0]

private def rect1 : List ℕ := [1]

private def rectLinks1 : List (List ℕ) := [
  [438486664, 436651656, 407291528, 54969992, 438486657, 436651649, 407291521, 54969985, 438486545, 436651537, 407291409, 54969873, 438485201, 436650193, 407290065, 54968529, 438470865, 436635857, 407275729, 54954193, 438327505, 436492497, 407132369, 54810833]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rectStep1 : stepOK 6 4 rect0 rect1 rectLinks1 := by
  apply stepOK_of_check table_6 table_4
  decide +kernel

private def rect2 : List ℕ := [3, 17, 18]

private def rectLinks2 : List (List ℕ) := [
  [0, 438486664, 423806600, 188925576, 69157963400, 137877440129, 137862760065, 137627879041, 69157963344, 137877440017, 137862759953, 137627878929, 69157962448, 137877438673, 137862758609, 137627877585, 69157951696, 137877424337, 137862744273, 137627863249, 69157837008, 137877280977, 137862600913, 137627719889]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rectStep2 : stepOK 6 4 rect1 rect2 rectLinks2 := by
  apply stepOK_of_check table_6 table_4
  decide +kernel

private def rect3 : List ℕ := [7, 19, 22, 273, 274, 292]

private def rectLinks3 : List (List ℕ) := [
  [0, 0, 438486664, 321046152, 69157963400, 69156128392, 137846245000, 137493923464, 69157963344, 69156128336, 137846244944, 137493923408, 69157962448, 69156127440, 137846244048, 137493922512, 69157951696, 69156116688, 137846233296, 137493911760, 69157837008, 69156002000, 137846118608, 137493797072],
  [0, 69157963400, 69143283336, 68908402312, 0, 69157963393, 69143283329, 68908402305, 206596916872, 275316393489, 275301713425, 275066832401, 206596916424, 275316392145, 275301712081, 275066831057, 206596909256, 275316377809, 275301697745, 275066816721, 206596823240, 275316234449, 275301554385, 275066673361],
  [69157963400, 0, 137877440136, 137759999624, 0, 69156128385, 137875605121, 137758164609, 275316393608, 275314558593, 344035870225, 343918429713, 275316393160, 275314558145, 344035868881, 343918428369, 275316385992, 275314550977, 344035854545, 343918414033, 275316299976, 275314464961, 344035711185, 343918270673]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rectStep3 : stepOK 6 4 rect2 rect3 rectLinks3 := by
  apply stepOK_of_check table_6 table_4
  decide +kernel

private def rect4 : List ℕ := [15, 23, 30, 51, 53, 60, 275, 278, 291, 293, 300, 4369, 4370, 4386, 4388, 4680]

private def rectLinks4 : List (List ℕ) := [
  [0, 0, 0, 438486664, 69157963400, 69156128392, 69126768264, 137493923464, 69157963344, 69156128336, 69126768208, 137493923408, 69157962448, 69156127440, 69126767312, 137493922512, 69157951696, 69156116688, 69126756560, 137493911760, 69157837008, 69156002000, 69126641872, 137493797072],
  [0, 0, 69157963400, 69040522888, 0, 206596916872, 275316393601, 275198953089, 412755347080, 550194300496, 618899097168, 618664216144, 412755346632, 550194299600, 618899096272, 618664215248, 412755339464, 550194288848, 618899085520, 618664204496, 412755253448, 550194174160, 618898970832, 618664089808],
  [69157963400, 0, 0, 137877440136, 0, 275314558600, 275285198472, 343786309256, 481474823816, 618911942280, 618882582152, 687383692880, 481474823368, 618911941832, 618882581704, 687383691984, 481474816200, 618911934664, 618882574536, 687383681232, 481474730184, 618911848648, 618882488520, 687383566544],
  [0, 412755347080, 412740667016, 412505785992, 0, 412755347073, 412740667009, 412505785985, 0, 412755346961, 412740666897, 412505785873, 756352730760, 825072206033, 825057525969, 824822644945, 756352727176, 825072191697, 825057511633, 824822630609, 756352669832, 825072048337, 825057368273, 824822487249],
  [412755347080, 0, 481474823816, 481357383304, 0, 550194300545, 618913777281, 618796336769, 0, 550194300433, 618913777169, 618796336657, 825072207496, 893791683280, 962511159505, 962393718993, 825072203912, 893791672528, 962511145169, 962393704657, 825072146568, 893791557840, 962511001809, 962393561297],
  [618913777288, 618911942224, 0, 687633254024, 618899097217, 0, 618882582082, 687618573953, 0, 618895427089, 618880747018, 687614903825, 962511160968, 962509325904, 962479965762, 1031230636241, 962511157384, 962509322320, 962479962178, 1031230621905, 962511100040, 962509264976, 962479904834, 1031230478545]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rectStep4 : stepOK 6 4 rect3 rect4 rectLinks4 := by
  apply stepOK_of_check table_6 table_4
  decide +kernel

private theorem rect_covers : Covers 6 4 4 rect4 :=
  (covers_succ (covers_succ (covers_succ (covers_succ (covers_zero _ _) rectStep1) rectStep2) rectStep3) rectStep4)

#print axioms rect_covers
private def squareReject : List ℕ := [0, 4733286536, 4733286536, 3793766024, 4733286536, 4733286536, 3793766024, 4733286536, 3793766024, 4733286536, 4733286536, 3793766024, 3793766024, 3793766024, 4733286536, 3793766024, 4733286536, 4733286536, 3793766024, 3793766024, 3793766024, 3793766024, 3793766024, 0, 3793766024, 4718610000, 4731454664, 0, 3793766024, 3793766024, 3793766024, 3793766024, 4718610000, 4731451528]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem square_remaining (i : Fin square5.length) :
    square5[i] ∈ ([33868] : List ℕ) ∨
      ¬(HoleAdmissible 20 6 (holesOf 5 5 square5[i]) ∧ HoleEven (holesOf 5 5 square5[i])) := by
  have cert : ∀ j : Fin square5.length, square5[j] ∈ ([33868] : List ℕ) ∨
      reject 20 6 5 5 square5[j] (squareReject[j.val]?.getD 0) = true := by decide +kernel
  exact (cert i).imp_right reject_sound

private def rectReject : List ℕ := [0, 423806600, 321046152, 0, 0, 321046152, 438486608, 423806600, 0, 0, 321046152, 438486216, 438486216, 438486216, 438486216, 436651208]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rect_remaining (i : Fin rect4.length) :
    rect4[i] ∈ ([51, 53, 291, 293] : List ℕ) ∨
      ¬(HoleAdmissible 20 6 (holesOf 6 4 rect4[i]) ∧ HoleEven (holesOf 6 4 rect4[i])) := by
  have cert : ∀ j : Fin rect4.length, rect4[j] ∈ ([51, 53, 291, 293] : List ℕ) ∨
      reject 20 6 6 4 rect4[j] (rectReject[j.val]?.getD 0) = true := by decide +kernel
  exact (cert i).imp_right reject_sound
/-- Active rows and columns are the initial segments in the stored representatives. -/
private def activeShape (r s bits nr nc : ℕ) : Prop :=
  (∀ i : Fin r, i.val < nr ↔ ∃ j : Fin s, (i,j) ∈ holesOf r s bits) ∧
  (∀ j : Fin s, j.val < nc ↔ ∃ i : Fin r, (i,j) ∈ holesOf r s bits)

private instance (r s bits nr nc : ℕ) : Decidable (activeShape r s bits nr nc) := by
  unfold activeShape
  infer_instance

private def activePerms (n k : ℕ) : List (Perm (Fin n)) :=
  (permsOfList (List.finRange n)).filter fun p =>
    (List.finRange n).all fun i => decide (i.val < k ↔ (p i).val < k)

private theorem in_activePerms {n k : ℕ} (p : Perm (Fin n))
    (hp : ∀ i : Fin n, i.val < k ↔ (p i).val < k) : p ∈ activePerms n k := by
  apply List.mem_filter.mpr
  refine ⟨mem_permsOfList_iff.mpr (fun {_} _ => List.mem_finRange _), ?_⟩
  exact List.all_eq_true.mpr fun i _ => decide_eq_true (hp i)

private def fixesBits {r s : ℕ} (bits : ℕ) (p : Perm (Fin r)) (q : Perm (Fin s)) : Prop :=
  ∀ i : Fin r, ∀ j : Fin s, (bitAt bits (i,j) = true ↔ bitAt bits (p i,q j) = true)

private instance {r s : ℕ} (bits : ℕ) (p : Perm (Fin r)) (q : Perm (Fin s)) :
    Decidable (fixesBits bits p q) := by unfold fixesBits; infer_instance

private theorem fixesBits_iff {r s bits : ℕ} (p : Perm (Fin r)) (q : Perm (Fin s)) :
    fixesBits bits p q ↔ HoleTransport (holesOf r s bits) (holesOf r s bits) p q := by
  constructor
  · intro h x
    obtain ⟨i,j⟩ := x
    change (i,j) ∈ holesOf r s bits ↔ (p i,q j) ∈ holesOf r s bits
    simpa only [mem_holesOf] using h i j
  · intro h i j
    have e : (i,j) ∈ holesOf r s bits ↔ (p i,q j) ∈ holesOf r s bits := h (i,j)
    simpa only [mem_holesOf] using e

/-- Even axis dimensions cancel the corresponding axis signature. -/
private def axisParity {n : ℕ} (p : Perm (Fin n)) (d : ℕ) : ℤˣ :=
  if d % 2 = 0 then 1 else Perm.sign p ^ d

private theorem axisParity_eq {n : ℕ} (p : Perm (Fin n)) (d : ℕ) :
    axisParity p d = Perm.sign p ^ d := by
  unfold axisParity
  split
  next h => exact (evenUnitPower _ (Nat.even_iff.mpr h)).symm
  next => rfl

private def positivePair {r s : ℕ} (bits : ℕ) (p : Perm (Fin r)) (q : Perm (Fin s)) : Bool :=
  if h : fixesBits bits p q then
    decide (axisParity p s * axisParity q r *
      Perm.sign (holePerm (holesOf r s bits) p q ((fixesBits_iff p q).mp h)) = 1)
  else true

private def positiveCheck (r s bits nr nc : ℕ) : Bool :=
  let cols := activePerms s nc
  (activePerms r nr).all fun p => cols.all fun q => positivePair bits p q

/-- Every stabilizer preserves the active rows and columns, so the two finite lists are exhaustive. -/
private theorem positiveCheck_sound {r s bits : ℕ} (nr nc : ℕ)
    (shape : activeShape r s bits nr nc) (ok : positiveCheck r s bits nr nc = true) :
    HoleEven (holesOf r s bits) := by
  intro p q h
  have hp : p ∈ activePerms r nr := by
    apply in_activePerms
    intro i
    rw [shape.1 i, shape.1 (p i)]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨q j,(h (i,j)).mp hj⟩
    · rintro ⟨j,hj⟩
      obtain ⟨k,rfl⟩ := q.surjective j
      exact ⟨k,(h (i,k)).mpr hj⟩
  have hq : q ∈ activePerms s nc := by
    apply in_activePerms
    intro j
    rw [shape.2 j, shape.2 (q j)]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨p i,(h (i,j)).mp hi⟩
    · rintro ⟨i,hi⟩
      obtain ⟨k,rfl⟩ := p.surjective i
      exact ⟨k,(h (k,j)).mpr hi⟩
  unfold positiveCheck at ok
  have checked := List.all_eq_true.mp (List.all_eq_true.mp ok p hp) q hq
  have fixed := (fixesBits_iff p q).mpr h
  unfold positivePair at checked
  rw [dite_eq_left fixed] at checked
  rw [occupied_sign_via_holes]
  simpa only [axisParity_eq] using of_decide_eq_true checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem square_good : HoleEven (holesOf 5 5 33868) :=
  positiveCheck_sound 4 4 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rect_good_51 : HoleEven (holesOf 6 4 51) :=
  positiveCheck_sound 2 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rect_good_53 : HoleEven (holesOf 6 4 53) :=
  positiveCheck_sound 2 3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rect_good_291 : HoleEven (holesOf 6 4 291) :=
  positiveCheck_sound 3 2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rect_good_293 : HoleEven (holesOf 6 4 293) :=
  positiveCheck_sound 3 3 (by decide +kernel) (by decide +kernel)

theorem rect_good (b : ℕ) (hb : b ∈ ([51,53,291,293] : List ℕ)) :
    HoleEven (holesOf 6 4 b) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact rect_good_51
  · exact rect_good_53
  · exact rect_good_291
  · exact rect_good_293

#print axioms square_good
#print axioms rect_good
/-- The admissible five-hole squares have exactly one orbit supporting sign. -/
theorem square_orbit_count : Nat.card (GoodHoleOrbit 20 6 5 5) = 1 := by
  apply count_good (winners := [33868]) (by decide : 5*5=20+5) square_covers square_remaining
  · intro i
    have checks : ∀ j : Fin ([33868] : List ℕ).length, ([33868] : List ℕ)[j] = 33868 := by decide
    rw [checks i]
    exact ⟨by decide +kernel,square_good⟩
  · intro i j _
    apply Fin.ext
    have hi : i.val < 1 := i.isLt
    have hj : j.val < 1 := j.isLt
    omega

/-- The admissible four-hole rectangles have exactly four orbits supporting sign. -/
theorem rectangle_orbit_count : Nat.card (GoodHoleOrbit 20 6 6 4) = 4 := by
  let wins : List ℕ := [51,53,291,293]
  apply count_good (winners := wins) (by decide : 6*4=20+4) rect_covers rect_remaining
  · intro i
    refine ⟨?_,rect_good _ (List.getElem_mem i.isLt)⟩
    have check : ∀ j : Fin wins.length, HoleAdmissible 20 6 (holesOf 6 4 wins[j]) := by
      dsimp [wins]
      decide +kernel
    exact check i
  · have check : ∀ i j : Fin wins.length,
        supportShape (holesOf 6 4 wins[i]) = supportShape (holesOf 6 4 wins[j]) → i = j := by
      dsimp [wins]
      decide +kernel
    exact fun {i j} => check i j

#print axioms square_orbit_count
#print axioms rectangle_orbit_count

end FiniteWitness
-- End finite hole atlas

/-- Actual sign-isotypic dimensions for the degree-15 square and its neighbors. -/
theorem finite_sign_multiplicities :
    Module.finrank ℂ (signSpace (Fin 20) 5 5 6) = 1 ∧
    Module.finrank ℂ (signSpace (Fin 20) 6 4 6) = 4 := by
  constructor
  · rw [finrank_signSpace_holes, Fintype.card_fin, FiniteWitness.square_orbit_count]
  · rw [finrank_signSpace_holes, Fintype.card_fin, FiniteWitness.rectangle_orbit_count]

/-- The signed cycle-index formula equals the actual sign multiplicity in
both tensor products of the finite witness. -/
theorem finite_sign_formula :
    exactCount 5 5 20 = (Module.finrank ℂ (signSpace (Fin 20) 5 5 6) : ℤ) ∧
    exactCount 6 4 20 = (Module.finrank ℂ (signSpace (Fin 20) 6 4 6) : ℤ) := by
  rw [finite_cycle_index_values.1, finite_cycle_index_values.2,
    finite_sign_multiplicities.1, finite_sign_multiplicities.2]
  decide

theorem finite_sign_deficit :
    (Module.finrank ℂ (signSpace (Fin 20) 5 5 6) : ℤ) -
    (Module.finrank ℂ (signSpace (Fin 20) 6 4 6) : ℤ) = -3 := by
  rw [finite_sign_multiplicities.1, finite_sign_multiplicities.2]
  decide

/-- A 4-dimensional sign space cannot embed in the 1-dimensional target sign space. -/
theorem finite_not_log_concave : ¬ EquivariantLogConcave (Fin 20) 6 := by
  intro H
  have h : EquivariantInjection (Fin 20) 6 4 5 5 6 := by
    unfold EquivariantLogConcave at H
    simp only [Fintype.card_fin] at H
    exact H 15 (by decide) (by decide)
  have impossible := signRank_le_of_injection h
  rw [finite_sign_multiplicities.1, finite_sign_multiplicities.2] at impossible
  omega

#print axioms finite_sign_multiplicities
#print axioms finite_sign_formula
#print axioms finite_sign_deficit
#print axioms finite_not_log_concave


end ZhuEquivariant43
