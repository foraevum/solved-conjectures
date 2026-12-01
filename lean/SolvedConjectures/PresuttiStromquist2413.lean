module
public import Lean.Elab.Tactic.Cbv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # Packing the permutation 2413

An occurrence uses four distinct positions in increasing order, with
the third value smallest, followed by the first, fourth and second.
All tuple sums use this single order of the four sampled labels. The
factor 24 converts their weights to the probability of the pattern.

The density functional and the parameters checked below are those of
Presutti and Stromquist, Permutation Patterns (2010), Theorem 7.2 and
Conjecture 10.1, doi:10.1017/CBO9780511902499.015.
-/

public section

noncomputable section

namespace PresuttiStromquist2413

set_option Elab.async false

open Filter Topology
open scoped BigOperators

abbrev Quad (α : Type*) := α × α × α × α

/-- The usual finite-permutation occurrence predicate. -/
def Occurs2413 {n : ℕ} (π : Equiv.Perm (Fin n)) (i j k l : Fin n) : Prop :=
  i < j ∧ j < k ∧ k < l ∧ π k < π i ∧ π i < π l ∧ π l < π j

/-- A common interval containing at least two entries must be the whole permutation. -/
def IsSimple {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b u v : Fin n, a < b →
    (∀ i, (a ≤ i ∧ i ≤ b) ↔ (u ≤ π i ∧ π i ≤ v)) →
    ∀ i, a ≤ i ∧ i ≤ b

def perm2413 : Equiv.Perm (Fin 4) where
  toFun := ![1, 3, 0, 2]
  invFun := ![2, 0, 3, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem isSimple_2413 : IsSimple perm2413 := by unfold IsSimple; decide

/-- Two coordinate comparisons and a probability mass on a finite set. -/
structure Sample (α : Type*) [Fintype α] where
  x : α → α → Prop
  y : α → α → Prop
  w : α → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

def hit {α : Type*} [Fintype α] (s : Sample α) : Quad α → Prop
  | (a,b,c,d) => s.x a b ∧ s.x b c ∧ s.x c d ∧ s.y c a ∧ s.y a d ∧ s.y d b

def weight4 {α : Type*} (w : α → ℝ) : Quad α → ℝ
  | (a,b,c,d) => w a * w b * w c * w d

noncomputable def indicator (p : Prop) : ℝ := by classical exact if p then 1 else 0

noncomputable def density {α : Type*} [Fintype α] (s : Sample α) : ℝ :=
  24 * ∑ q : Quad α, weight4 s.w q * indicator (hit s q)

structure Template (n : ℕ) where
  perm : Equiv.Perm (Fin n)
  w : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

def Template.sample {n} (t : Template n) : Sample (Fin n) :=
  ⟨(· < ·), fun i j => t.perm i < t.perm j, t.w, t.nonneg, t.total⟩

noncomputable def num {n} (t : Template n) : ℝ := density t.sample

theorem num_eq_weighted_count {n} (t : Template n) :
    num t = 24 * ∑ i, ∑ j, ∑ k, ∑ l,
      t.w i * t.w j * t.w k * t.w l * indicator (Occurs2413 t.perm i j k l) := by
  simp only [num, density, Fintype.sum_prod_type]
  rfl

noncomputable def fourth {n} (t : Template n) := ∑ i, t.w i ^ 4

/-- Lexicographic comparisons in both coordinates of an actual substitution. -/
def inflate {n α} [Fintype α] (t : Template n) (s : Sample α) : Sample (Fin n × α) where
  x a b := a.1 < b.1 ∨ a.1 = b.1 ∧ s.x a.2 b.2
  y a b := t.perm a.1 < t.perm b.1 ∨ a.1 = b.1 ∧ s.y a.2 b.2
  w a := t.w a.1 * s.w a.2
  nonneg a := mul_nonneg (t.nonneg _) (s.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, s.total, t.total]

private def zip4 {α β : Type*} : Quad α × Quad β ≃ Quad (α × β) where
  toFun := fun ⟨⟨a,b,c,d⟩, ⟨i,j,k,l⟩⟩ => ((a,i),(b,j),(c,k),(d,l))
  invFun := fun ⟨⟨a,i⟩, ⟨b,j⟩, ⟨c,k⟩, ⟨d,l⟩⟩ => ((a,b,c,d),(i,j,k,l))
  left_inv _ := rfl
  right_inv _ := rfl

private def same {α : Type*} : Quad α → Prop
  | (a,b,c,d) => b = a ∧ c = a ∧ d = a

private theorem weak_orders {n} (π : Equiv.Perm (Fin n)) (a b c d : Fin n)
    (x₁ : a ≤ b) (x₂ : b ≤ c) (x₃ : c ≤ d)
    (y₁ : π c ≤ π a) (y₂ : π a ≤ π d) (y₃ : π d ≤ π b) :
    same (a,b,c,d) ∨ Occurs2413 π a b c d := by
  by_cases h₁ : a = b
  · subst b
    have h := π.injective (le_antisymm y₃ y₂)
    subst d
    exact Or.inl ⟨rfl, le_antisymm x₃ x₂, rfl⟩
  by_cases h₂ : b = c
  · subst c
    have h := π.injective (le_antisymm y₁ (y₂.trans y₃))
    exact (h₁ h.symm).elim
  by_cases h₃ : c = d
  · subst d
    have h := π.injective (le_antisymm y₁ y₂)
    exact (h₁ (le_antisymm x₁ (h ▸ x₂))).elim
  right
  exact ⟨lt_of_le_of_ne x₁ h₁, lt_of_le_of_ne x₂ h₂, lt_of_le_of_ne x₃ h₃,
    lt_of_le_of_ne y₁ (fun e => h₁ (le_antisymm x₁ (π.injective e ▸ x₂))),
    lt_of_le_of_ne y₂ (fun e => h₁ (le_antisymm x₁ ((x₂.trans x₃).trans (π.injective e).symm.le))),
    lt_of_le_of_ne y₃ (fun e => h₂ (le_antisymm x₂ (x₃.trans (π.injective e).le)))⟩

private theorem splitHit {n α} [Fintype α] (t : Template n) (s : Sample α)
    (u : Quad (Fin n)) (v : Quad α) :
    indicator (hit (inflate t s) (zip4 (u,v))) =
      indicator (hit t.sample u) + indicator (same u) * indicator (hit s v) := by
  classical
  rcases u with ⟨a,b,c,d⟩
  rcases v with ⟨i,j,k,l⟩
  by_cases hs : same (a,b,c,d)
  · rcases hs with ⟨rfl,rfl,rfl⟩
    by_cases hp : s.x i j ∧ s.x j k ∧ s.x k l ∧ s.y k i ∧ s.y i l ∧ s.y l j <;>
      simp [same, indicator, hit, inflate, Template.sample, zip4, hp]
  by_cases h : Occurs2413 t.perm a b c d
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
    simp [indicator, hit, inflate, Template.sample, zip4, *]
  have hn : ¬ hit (inflate t s) (zip4 ((a,b,c,d),(i,j,k,l))) := by
    rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    apply (weak_orders t.perm a b c d
      (h₁.elim le_of_lt (fun e => e.1.le)) (h₂.elim le_of_lt (fun e => e.1.le))
      (h₃.elim le_of_lt (fun e => e.1.le)) (h₄.elim le_of_lt (fun e => (congrArg t.perm e.1).le))
      (h₅.elim le_of_lt (fun e => (congrArg t.perm e.1).le))
      (h₆.elim le_of_lt (fun e => (congrArg t.perm e.1).le))).elim hs h
  have hn' : ¬ hit t.sample (a,b,c,d) := h
  simp [indicator, hn, hn', hs]

private theorem sum_weight4 {α} [Fintype α] (s : Sample α) :
    ∑ v : Quad α, weight4 s.w v = 1 := by
  simp [Fintype.sum_prod_type, weight4, ← Finset.mul_sum, s.total]

private theorem sum_same {n} (t : Template n) :
    ∑ u : Quad (Fin n), weight4 t.w u * indicator (same u) = fourth t := by
  classical
  simp only [Fintype.sum_prod_type, fourth]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp [weight4, same, indicator, pow_succ]
      · intro d _ hd
        simp [same, indicator, hd]
      · simp
    · intro c _ hc
      simp [same, indicator, hc]
    · simp
  · intro b _ hb
    simp [same, indicator, hb]
  · simp

/-- Exact one-level substitution identity, with the child sampled independently in each block. -/
theorem substitution_density {n α} [Fintype α] (t : Template n) (s : Sample α) :
    density (inflate t s) = num t + fourth t * density s := by
  classical
  let f := fun q : Quad (Fin n × α) => weight4 (inflate t s).w q * indicator (hit (inflate t s) q)
  have h := Fintype.sum_equiv (zip4 : Quad (Fin n) × Quad α ≃ _) (fun p => f (zip4 p)) f
    (fun _ => rfl)
  change 24 * ∑ q, f q = _
  rw [← h, Fintype.sum_prod_type]
  have expand (u : Quad (Fin n)) (v : Quad α) :
      f (zip4 (u,v)) = (weight4 t.w u * indicator (hit t.sample u)) * weight4 s.w v +
        (weight4 t.w u * indicator (same u)) * (weight4 s.w v * indicator (hit s v)) := by
    dsimp only [f]
    rw [splitHit]
    rcases u with ⟨a,b,c,d⟩
    rcases v with ⟨i,j,k,l⟩
    simp only [weight4, zip4, Equiv.coe_fn_mk, inflate]
    ring
  simp_rw [expand, Finset.sum_add_distrib, ← Finset.mul_sum, sum_weight4, mul_one]
  rw [← Finset.sum_mul, sum_same]
  unfold num density
  simp only [Template.sample]
  ring



/-- Number of occurrences in an ordinary permutation. -/
def finiteOccurrences {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun q : Quad (Fin n) =>
    decide (q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
      π q.2.2.1 < π q.1 ∧ π q.1 < π q.2.2.2 ∧ π q.2.2.2 < π q.2.1)).card

/-- Ordinary pattern density. Its combinatorial interpretation uses n ≥ 4. -/
def ordinaryDensity {n : ℕ} (π : Equiv.Perm (Fin n)) : ℚ :=
  (finiteOccurrences π : ℚ) / n.choose 4

def equalWeights {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n) : Template n where
  perm := π
  w _ := (n : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [nsmul_eq_mul, Nat.ne_of_gt hn]

theorem equalWeights_num {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n) :
    num (equalWeights π hn) = 24 * finiteOccurrences π / (n : ℝ)^4 := by
  classical
  let t := equalWeights π hn
  have hc : (finiteOccurrences π : ℝ) =
      ∑ q : Quad (Fin n), indicator (hit t.sample q) := by
    unfold finiteOccurrences
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    rintro ⟨a,b,c,d⟩ _
    by_cases h : Occurs2413 π a b c d
    · have hh : hit t.sample (a,b,c,d) := h
      unfold Occurs2413 at h
      simp [indicator, hh, h]
    · have hh : ¬ hit t.sample (a,b,c,d) := h
      unfold Occurs2413 at h
      simp [indicator, hh, h]
  rw [hc]
  change 24 * ∑ q : Quad (Fin n), weight4 t.w q * indicator (hit t.sample q) = _
  have hw (q : Quad (Fin n)) : weight4 t.w q = ((n : ℝ)^4)⁻¹ := by
    rcases q with ⟨a,b,c,d⟩
    change (n : ℝ)⁻¹ * _ * _ * _ = _
    simp [t, equalWeights, mul_assoc, pow_succ]
  simp_rw [hw, ← Finset.mul_sum]
  ring


/-- Depth-k words record the independent block choices along a branch. -/
def Word (n : ℕ) : ℕ → Type
  | 0 => Unit
  | k+1 => Fin n × Word n k

instance wordFintype (n : ℕ) : (k : ℕ) → Fintype (Word n k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => by
    letI := wordFintype n k
    exact inferInstanceAs (Fintype (Fin n × Word n k))

def levels {n} (t : Template n) : (k : ℕ) → Sample (Word n k)
  | 0 => ⟨fun _ _ => False, fun _ _ => False, fun _ => 1,
      fun _ => by norm_num, by change (∑ _ : Unit, (1 : ℝ)) = 1; simp⟩
  | k+1 => inflate t (levels t k)

theorem level_succ {n} (t : Template n) (k : ℕ) :
    density (levels t (k+1)) = num t + fourth t * density (levels t k) :=
  substitution_density t (levels t k)

theorem fourth_lt_one {n} (t : Template n) (h : ∀ i, t.w i < 1) : fourth t < 1 := by
  have hex : ∃ i, 0 < t.w i := by
    by_contra! hn
    have he : ∀ i, t.w i = 0 := fun i => le_antisymm (hn i) (t.nonneg i)
    simpa [he] using t.total
  obtain ⟨j,hj⟩ := hex
  rw [← t.total]
  apply Finset.sum_lt_sum
  · intro i _
    have h₁ := t.nonneg i
    have h₂ := (h i).le
    calc
      t.w i ^ 4 = t.w i ^ 3 * t.w i := by ring
      _ ≤ 1 * t.w i := mul_le_mul_of_nonneg_right (pow_le_one₀ h₁ h₂) h₁
      _ = _ := one_mul _
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    calc
      t.w j ^ 4 = t.w j ^ 3 * t.w j := by ring
      _ < 1 * t.w j := mul_lt_mul_of_pos_right (pow_lt_one₀ hj.le (h j) (by decide)) hj
      _ = _ := one_mul _

/-- Exact limiting density of the lexicographic blow-ups. The nondegeneracy
condition excludes the single block of full mass, for which the quotient
has zero denominator and recursion does not determine an internal order. -/
theorem selfSimilar_density {n} (t : Template n) (h : ∀ i, t.w i < 1) :
    Tendsto (fun k => density (levels t k)) atTop (𝓝 (num t / (1-fourth t))) := by
  let r := fourth t
  let p := num t / (1-r)
  have hr : r < 1 := fourth_lt_one t h
  have h₀ : 0 ≤ r := Finset.sum_nonneg (fun i _ => pow_nonneg (t.nonneg i) _)
  have hfix : num t + r*p = p := by
    dsimp only [p]
    field_simp [ne_of_gt (sub_pos.mpr hr)]
    ring
  have formula (k : ℕ) : density (levels t k) = p + r^k*(density (levels t 0)-p) := by
    induction k with
    | zero => ring
    | succ k ih =>
      rw [level_succ, ih, pow_succ]
      change num t + r * _ = _
      linear_combination hfix
  rw [show (fun k => density (levels t k)) =
    (fun k => p + r^k*(density (levels t 0)-p)) from funext formula]
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ hr).mul_const (density (levels t 0)-p)
  simpa [p,r] using hz.const_add p

/-- The permutation of depth-k words acts on each letter by the template. -/
def wordPermutation {n} (t : Template n) : (k : ℕ) → Equiv.Perm (Word n k)
  | 0 => Equiv.refl _
  | k+1 => t.perm.prodCongr (wordPermutation t k)

theorem levels_y_order {n} (t : Template n) (k : ℕ) (u v : Word n k) :
    (levels t k).y u v ↔ (levels t k).x (wordPermutation t k u) (wordPermutation t k v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases u with ⟨a,i⟩
    rcases v with ⟨b,j⟩
    change (t.perm a < t.perm b ∨ a = b ∧ (levels t k).y i j) ↔
      (t.perm a < t.perm b ∨ t.perm a = t.perm b ∧
        (levels t k).x (wordPermutation t k i) (wordPermutation t k j))
    rw [ih]
    simp

/-- The position relation at every finite depth really is a strict total order. -/
theorem levels_position_order {n} (t : Template n) (k : ℕ) :
    (∀ u, ¬ (levels t k).x u u) ∧
    (∀ u v w, (levels t k).x u v → (levels t k).x v w → (levels t k).x u w) ∧
    (∀ u v, (levels t k).x u v ∨ u = v ∨ (levels t k).x v u) := by
  induction k with
  | zero => exact ⟨fun _ h => h, fun _ _ _ h _ => h, fun u v => Or.inr (Or.inl (Subsingleton.elim (α := Unit) u v))⟩
  | succ k ih =>
    obtain ⟨hir,htr,htot⟩ := ih
    refine ⟨?_,?_,?_⟩
    · rintro ⟨a,i⟩ (h | ⟨_,h⟩)
      · exact lt_irrefl a h
      · exact hir i h
    · rintro ⟨a,i⟩ ⟨b,j⟩ ⟨c,l⟩ (h | ⟨rfl,h⟩) (h' | ⟨rfl,h'⟩)
      · exact Or.inl (h.trans h')
      · exact Or.inl h
      · exact Or.inl h'
      · exact Or.inr ⟨rfl,htr i j l h h'⟩
    · rintro ⟨a,i⟩ ⟨b,j⟩
      rcases lt_trichotomy a b with h | rfl | h
      · exact Or.inl (Or.inl h)
      · rcases htot i j with h | rfl | h
        · exact Or.inl (Or.inr ⟨rfl,h⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl,h⟩))
      · exact Or.inr (Or.inr (Or.inl h))

/-- At full mass on one letter, the discrete starting convention never
separates any four positive-weight paths. -/
theorem full_mass_levels {n : Nat} (t : Template n) (i : Fin n) (hi : t.w i = 1) :
    num t = 0 ∧ fourth t = 1 ∧ ∀ k, density (levels t k) = 0 := by
  classical
  have hsum := Finset.add_sum_erase Finset.univ t.w (Finset.mem_univ i)
  rw [hi, t.total] at hsum
  have off (j : Fin n) (hj : j ≠ i) : t.w j = 0 := by
    have low := Finset.single_le_sum (s := Finset.univ.erase i) (f := t.w)
      (fun x _ => t.nonneg x) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    linarith [t.nonneg j]
  have hn : num t = 0 := by
    unfold num density
    have zero (q : Quad (Fin n)) : weight4 t.sample.w q * indicator (hit t.sample q) = 0 := by
      rcases q with ⟨a,b,c,d⟩
      by_cases h : hit t.sample (a,b,c,d)
      · have hab : a < b := h.1
        by_cases ha : a = i
        · subst a
          simp [weight4,Template.sample,off b hab.ne']
        · simp [weight4,Template.sample,off a ha]
      · simp [indicator,h]
    simp [zero]
  have hf : fourth t = 1 := by
    unfold fourth
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      simp [off j hj]
    · simp
  refine ⟨hn,hf,?_⟩
  intro k
  induction k with
  | zero =>
    have empty (q : Quad (Word n 0)) : ¬hit (levels t 0) q := by
      rcases q with ⟨a,b,c,d⟩
      exact fun h => h.1
    simp [density,indicator,empty]
  | succ k ih => simp [level_succ,hn,ih]

/-- The finite-word limit for every normalized weight vector. In the
one-letter case division by zero has Lean's value zero, and every finite
word level already has zero density. -/
theorem selfSimilar_density_all {n : Nat} (t : Template n) :
    Tendsto (fun k => density (levels t k)) atTop (𝓝 (num t / (1-fourth t))) := by
  by_cases h : ∀ i, t.w i < 1
  · exact selfSimilar_density t h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hle : t.w i ≤ 1 := by
    rw [← t.total]
    exact Finset.single_le_sum (fun j _ => t.nonneg j) (Finset.mem_univ i)
  obtain ⟨hn,hf,hlevels⟩ := full_mass_levels t i (le_antisymm hle hi)
  simpa only [hn,hf,zero_div,hlevels] using
    (tendsto_const_nhds : Tendsto (fun _ : Nat => (0 : ℝ)) atTop (𝓝 0))


namespace FiniteWitness

/-- Canonical rank of an injective coordinate on a finite labelled point set. -/
noncomputable def rankBy {α : Type*} [Fintype α] {n : Nat}
    (hn : Fintype.card α = n) (f : α → Nat) (hf : Function.Injective f) : α ≃ Fin n := by
  letI := LinearOrder.lift' f hf
  exact (Fintype.orderIsoFinOfCardEq α hn).symm.toEquiv

theorem rankBy_lt {α : Type*} [Fintype α] {n : Nat}
    (hn : Fintype.card α = n) (f : α → Nat) (hf : Function.Injective f) (a b : α) :
    rankBy hn f hf a < rankBy hn f hf b ↔ f a < f b := by
  let := LinearOrder.lift' f hf
  exact (Fintype.orderIsoFinOfCardEq α hn).symm.lt_iff_lt

end FiniteWitness

section RationalReplication
open Filter Set
open scoped Topology

private noncomputable def blockMean {α : Type*} [Fintype α] (w f : α → ℝ) : ℝ :=
  ∑ i, w i * f i

private noncomputable def blockMean4 {α : Type*} [Fintype α] (w : α → ℝ)
    (f : α → α → α → α → ℝ) : ℝ :=
  blockMean w (fun a => blockMean w (fun b => blockMean w (fun c => blockMean w (f a b c))))

private theorem blockMean4_map {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (p : β → α)
    (h : ∀ f : α → ℝ, blockMean w f = blockMean v (fun i => f (p i)))
    (f : α → α → α → α → ℝ) :
    blockMean4 w f = blockMean4 v (fun a b c d => f (p a) (p b) (p c) (p d)) := by
  unfold blockMean4
  simp_rw [h]

private theorem blockMean4_mono {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) {f g : α → α → α → α → ℝ}
    (h : ∀ a b c d, f a b c d ≤ g a b c d) :
    blockMean4 w f ≤ blockMean4 w g := by
  have mono {u v : α → ℝ} (huv : ∀ i, u i ≤ v i) : blockMean w u ≤ blockMean w v :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (huv i) (hw i))
  exact mono (fun a => mono (fun b => mono (fun c => mono (h a b c))))

private theorem num_eq_blockMean4 {n} (t : Template n) :
    num t = 24*blockMean4 t.w (fun a b c d => indicator (Occurs2413 t.perm a b c d)) := by
  rw [num_eq_weighted_count]
  simp only [blockMean4,blockMean,Finset.mul_sum,mul_assoc]

/-- Realize an integer block distribution as an ordinary permutation. Ties inside
each block are ordered consistently in the two coordinates. -/
theorem rational_replication {n M : ℕ} (t : Template n) (c : Fin n → ℕ)
    (hc : ∑ i, c i = M) (hm : 0 < M) (hw : ∀ i, t.w i = (c i : ℝ)/M) :
    ∃ p : Equiv.Perm (Fin M), num t ≤ 24*finiteOccurrences p/(M:ℝ)^4 := by
  classical
  let A := (i : Fin n) × Fin (c i)
  have cardA : Fintype.card A = M := by simp [A,hc]
  have hci (i : Fin n) : c i ≤ M := by
    rw [← hc]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)
  let key (p : Equiv.Perm (Fin n)) (a : A) := (p a.1).val*M + a.2.val
  have strict (p : Equiv.Perm (Fin n)) (a b : A) (h : p a.1 < p b.1) :
      key p a < key p b := by
    have h' : (p a.1).val+1 ≤ (p b.1).val := h
    calc
      _ < (p a.1).val*M + M := Nat.add_lt_add_left (a.2.isLt.trans_le (hci _)) _
      _ = ((p a.1).val+1)*M := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ (p b.1).val*M := Nat.mul_le_mul_right M h'
      _ ≤ _ := Nat.le_add_right _ _
  have inj (p : Equiv.Perm (Fin n)) : Function.Injective (key p) := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    rcases lt_trichotomy (p a) (p b) with lt | eq | gt
    · exact (ne_of_lt (strict p ⟨a,x⟩ ⟨b,y⟩ lt) h).elim
    · have hab := p.injective eq
      subst b
      have hxy : x = y := Fin.ext (Nat.add_left_cancel h)
      subst y
      rfl
    · exact (ne_of_gt (strict p ⟨b,y⟩ ⟨a,x⟩ gt) h).elim
  let rank (p : Equiv.Perm (Fin n)) : A ≃ Fin M := FiniteWitness.rankBy cardA (key p) (inj p)
  have rankLt (p : Equiv.Perm (Fin n)) {a b : A} (h : p a.1 < p b.1) :
      rank p a < rank p b :=
    (FiniteWitness.rankBy_lt cardA (key p) (inj p) a b).2 (strict p a b h)
  let e := rank (Equiv.refl _)
  let p := e.symm.trans (rank t.perm)
  let v : A → ℝ := fun _ => (M:ℝ)⁻¹
  have hp (a b c' d : A) (h : Occurs2413 t.perm a.1 b.1 c'.1 d.1) :
      Occurs2413 p (e a) (e b) (e c') (e d) := by
    rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
    simp only [Occurs2413,p,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact ⟨rankLt (Equiv.refl _) h1,rankLt (Equiv.refl _) h2,rankLt (Equiv.refl _) h3,
      rankLt _ h4, rankLt _ h5,rankLt _ h6⟩
  have hpush (f : Fin n → ℝ) :
      blockMean t.w f = blockMean v (fun a => f a.1) := by
    unfold blockMean
    rw [Fintype.sum_sigma]
    simp only [v,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hw,div_eq_mul_inv,mul_assoc]
  have hpush' (f : Fin M → ℝ) :
      blockMean (equalWeights p hm).w f = blockMean v (fun a => f (e a)) := by
    exact (e.sum_comp (fun i => (M:ℝ)⁻¹*f i)).symm
  refine ⟨p,?_⟩
  rw [← equalWeights_num p hm,num_eq_blockMean4 t,num_eq_blockMean4 (equalWeights p hm)]
  rw [blockMean4_map _ v Sigma.fst hpush,blockMean4_map _ v e hpush']
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply blockMean4_mono v (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  intro a b c' d
  by_cases h : Occurs2413 t.perm a.1 b.1 c'.1 d.1
  · simp [indicator,h,hp a b c' d h,equalWeights]
  · by_cases hh : Occurs2413 p (e a) (e b) (e c') (e d) <;> simp [indicator,h,hh,equalWeights]

/-- Arbitrarily large ordinary permutations realize at least the weighted
numerator. Enlarging all block multiplicities preserves their ratios. -/
theorem rational_replication_unbounded {n M : ℕ} (t : Template n) (c : Fin n → ℕ)
    (hc : ∑ i, c i = M) (hm : 0 < M) (hw : ∀ i, t.w i = (c i : ℝ)/M) (N : ℕ) :
    ∃ m ≥ N, ∃ p : Equiv.Perm (Fin m), num t ≤ (ordinaryDensity p : ℝ) := by
  let k := N+4
  have hk : 0 < k := by dsimp [k]; omega
  have hKM : k ≤ k*M := by simpa using Nat.mul_le_mul_left k (show 1 ≤ M from hm)
  have hm' : 4 ≤ k*M := (show 4 ≤ k by dsimp [k]; omega).trans hKM
  obtain ⟨p,hp⟩ := rational_replication t (fun i => k*c i) (M:=k*M)
    (by rw [← Finset.mul_sum,hc]) (Nat.mul_pos hk hm) (by
      intro i
      rw [hw]
      push_cast
      exact (mul_div_mul_left _ _ (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0)).symm)
  refine ⟨k*M,(show N ≤ k by dsimp [k]; omega).trans hKM,p,hp.trans ?_⟩
  let m := k*M
  have h0 : 0 < (m:ℝ) := by exact_mod_cast Nat.mul_pos hk hm
  have hC : 0 < (m.choose 4 : ℝ) := by exact_mod_cast Nat.choose_pos hm'
  have hnat := Nat.descFactorial_le_pow m 4
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hnat
  have hBound : 24*(m.choose 4 : ℝ) ≤ (m:ℝ)^4 := by
    norm_num [Nat.factorial] at hnat
    exact_mod_cast hnat
  change 24*(finiteOccurrences p:ℝ)/(m:ℝ)^4 ≤ ((ordinaryDensity p : ℚ):ℝ)
  simp only [ordinaryDensity,Rat.cast_div,Rat.cast_natCast]
  apply (div_le_div_iff₀ (pow_pos h0 _) hC).mpr
  calc
    _ = (finiteOccurrences p:ℝ)*(24*(m.choose 4:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound (by positivity)

private def wordCopies {n : ℕ} (c : Fin n → ℕ) : (k : ℕ) → Word n k → ℕ
  | 0, _ => 1
  | k+1, u => c u.1 * wordCopies c k u.2

private theorem wordCopies_sum {n M : ℕ} (c : Fin n → ℕ) (hc : ∑ i, c i = M) (k : ℕ) :
    ∑ u : Word n k, wordCopies c k u = M^k := by
  induction k with
  | zero => change (∑ _ : Unit, (1:ℕ)) = _; simp
  | succ k ih =>
    change (∑ u : Fin n × Word n k, c u.1 * wordCopies c k u.2) = M^(k+1)
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,ih,← Finset.sum_mul,hc,pow_succ,mul_comm M]

private theorem levelMass_ratio {n M : ℕ} (t : Template n) (c : Fin n → ℕ)
    (hw : ∀ i, t.w i = (c i : ℝ)/M) (k : ℕ) (u : Word n k) :
    (levels t k).w u = (wordCopies c k u : ℝ)/(M:ℝ)^k := by
  induction k with
  | zero => simp [levels,wordCopies]
  | succ k ih =>
    rcases u with ⟨i,u⟩
    change t.w i*(levels t k).w u = ((c i*wordCopies c k u:ℕ):ℝ)/(M:ℝ)^(k+1)
    rw [hw,ih,Nat.cast_mul,pow_succ,div_mul_div_comm,mul_comm (M:ℝ) ((M:ℝ)^k)]

private theorem density_as_blockMean4 {α : Type*} [Fintype α] (s : Sample α) :
    density s = 24*blockMean4 s.w (fun a b c d => indicator (hit s (a,b,c,d))) := by
  simp only [density,blockMean4,blockMean,Fintype.sum_prod_type,Finset.mul_sum,weight4,mul_assoc]

/-- Relabel the two coordinate orders on depth-k words by one finite permutation.
The multiplicity of a word is the product of the multiplicities of its letters. -/
theorem rational_level_template {n M : ℕ} (t : Template n) (c : Fin n → ℕ)
    (hc : ∑ i, c i = M) (_hm : 0 < M) (hw : ∀ i, t.w i = (c i : ℝ)/M) (k : ℕ) :
    ∃ (T : Template (Fintype.card (Word n k))) (C : Fin (Fintype.card (Word n k)) → ℕ),
      num T = density (levels t k) ∧ (∑ i, C i) = M^k ∧
      ∀ i, T.w i = (C i : ℝ)/((M^k : ℕ):ℝ) := by
  classical
  let s := levels t k
  obtain ⟨hir,htr,htot⟩ := levels_position_order t k
  let : IsStrictTotalOrder (Word n k) s.x := {
    irrefl := hir
    trans := htr
    trichotomous := fun a b hab hba => ((htot a b).resolve_left hab).resolve_right hba }
  let := linearOrderOfSTO s.x
  let e := (Fintype.orderIsoFinOfCardEq (Word n k) rfl).symm.toEquiv
  have xe (a b : Word n k) : e a < e b ↔ s.x a b :=
    (Fintype.orderIsoFinOfCardEq (Word n k) rfl).symm.lt_iff_lt
  let T : Template (Fintype.card (Word n k)) := {
    perm := e.symm.trans ((wordPermutation t k).trans e)
    w := fun i => s.w (e.symm i)
    nonneg := fun i => s.nonneg _
    total := (e.symm.sum_comp s.w).trans s.total }
  let C := fun i => wordCopies c k (e.symm i)
  refine ⟨T,C,?_,(e.symm.sum_comp _).trans (wordCopies_sum c hc k),?_⟩
  · have hpush (f : Fin (Fintype.card (Word n k)) → ℝ) :
        blockMean T.w f = blockMean s.w (fun a => f (e a)) := by
      have h := (e.sum_comp (fun i => T.w i*f i)).symm
      simpa only [blockMean,T,Equiv.symm_apply_apply] using h
    rw [num_eq_blockMean4,density_as_blockMean4,blockMean4_map _ s.w e hpush]
    congr 1
    apply congrArg (blockMean4 s.w)
    funext a b c' d
    apply congrArg indicator
    apply propext
    simp only [Occurs2413,T,Equiv.trans_apply,Equiv.symm_apply_apply,hit,xe,s,← levels_y_order]
  · intro i
    simpa only [T,C,s,Nat.cast_pow] using levelMass_ratio t c hw k (e.symm i)

/-- Every strict lower threshold for the recursive rate is exceeded by ordinary
permutations of unbounded size, with their usual binomial normalization. -/
theorem selfSimilar_ordinary_lower_bound {n M : ℕ} (t : Template n) (c : Fin n → ℕ)
    (hc : ∑ i, c i = M) (hm : 0 < M) (hw : ∀ i, t.w i = (c i : ℝ)/M)
    (hn : ∀ i, t.w i < 1) {z : ℝ} (hz : z < num t/(1-fourth t)) (N : ℕ) :
    ∃ m ≥ N, ∃ p : Equiv.Perm (Fin m), z < (ordinaryDensity p : ℝ) := by
  have he : ∀ᶠ k in atTop, z < density (levels t k) :=
    (selfSimilar_density t hn) (Ioi_mem_nhds hz)
  obtain ⟨k,hk⟩ := he.exists
  obtain ⟨T,C,hnum,hsum,hmass⟩ := rational_level_template t c hc hm hw k
  obtain ⟨m,hN,p,hp⟩ := rational_replication_unbounded T C hsum (pow_pos hm _) hmass N
  exact ⟨m,hN,p,lt_of_lt_of_le (hnum.symm ▸ hk) hp⟩

end RationalReplication


/-! ## A weighted template on the 300 monotone runs

Rows are in horizontal order. Each row lists the vertical rank of its run
and the number of original points in that run. -/
namespace RunTemplate

def rows : List (Nat × Nat) :=
  [(75,42), (77,2), (79,1), (81,2), (83,1), (85,1), (87,2), (89,1), (91,2), (93,1),
   (95,2), (97,1), (99,2), (101,1), (103,2), (105,1), (107,1), (109,2), (111,1), (113,1),
   (115,1), (117,1), (119,2), (121,1), (123,1), (125,1), (127,1), (129,1), (131,1), (133,1),
   (135,2), (137,1), (139,1), (141,1), (143,1), (145,1), (147,1), (149,1), (151,1), (153,1),
   (155,1), (157,1), (159,1), (161,1), (163,1), (165,1), (167,1), (169,1), (171,1), (173,1),
   (175,1), (177,1), (179,1), (181,1), (183,1), (185,1), (187,1), (189,1), (191,1), (193,1),
   (195,1), (197,1), (199,1), (201,1), (203,1), (205,1), (207,1), (209,1), (211,1), (213,1),
   (215,1), (217,1), (219,1), (221,1), (223,3), (299,42), (74,3), (298,2), (73,1), (297,1),
   (72,1), (296,2), (71,1), (295,1), (70,1), (294,1), (69,1), (293,2), (68,1), (292,1),
   (67,1), (291,2), (66,1), (290,1), (65,1), (289,2), (64,1), (288,1), (63,1), (287,2),
   (62,1), (286,1), (61,1), (285,2), (60,1), (284,1), (59,1), (283,1), (58,1), (282,2),
   (57,1), (281,1), (56,1), (280,1), (55,1), (279,1), (54,1), (278,1), (53,1), (277,2),
   (52,1), (276,1), (51,1), (275,1), (50,1), (274,1), (49,1), (273,1), (48,1), (272,1),
   (47,1), (271,1), (46,1), (270,1), (45,1), (269,2), (44,1), (268,1), (43,1), (267,1),
   (42,1), (266,1), (41,1), (265,1), (40,1), (264,1), (39,1), (263,1), (38,1), (262,1),
   (37,1), (261,1), (36,1), (260,1), (35,1), (259,1), (34,1), (258,1), (33,1), (257,1),
   (32,1), (256,1), (31,1), (255,1), (30,2), (254,1), (29,1), (253,1), (28,1), (252,1),
   (27,1), (251,1), (26,1), (250,1), (25,1), (249,1), (24,1), (248,1), (23,1), (247,1),
   (22,2), (246,1), (21,1), (245,1), (20,1), (244,1), (19,1), (243,1), (18,1), (242,1),
   (17,2), (241,1), (16,1), (240,1), (15,1), (239,1), (14,2), (238,1), (13,1), (237,1),
   (12,2), (236,1), (11,1), (235,1), (10,2), (234,1), (9,1), (233,1), (8,2), (232,1),
   (7,1), (231,1), (6,2), (230,1), (5,1), (229,1), (4,1), (228,1), (3,2), (227,1),
   (2,1), (226,1), (1,2), (225,3), (0,42), (76,3), (78,1), (80,1), (82,1), (84,1),
   (86,1), (88,1), (90,1), (92,1), (94,1), (96,1), (98,1), (100,1), (102,1), (104,1),
   (106,1), (108,1), (110,1), (112,1), (114,1), (116,1), (118,1), (120,1), (122,1), (124,1),
   (126,1), (128,1), (130,1), (132,1), (134,1), (136,1), (138,1), (140,1), (142,1), (144,1),
   (146,1), (148,1), (150,1), (152,1), (154,1), (156,1), (158,1), (160,1), (162,1), (164,2),
   (166,1), (168,1), (170,1), (172,1), (174,1), (176,1), (178,1), (180,2), (182,1), (184,1),
   (186,1), (188,1), (190,2), (192,1), (194,1), (196,2), (198,1), (200,2), (202,1), (204,2),
   (206,1), (208,2), (210,1), (212,2), (214,1), (216,1), (218,2), (220,1), (222,2), (224,42)]

theorem rows_length : rows.length = 300 := by decide +kernel

def row (i : Fin 300) : Nat × Nat := rows[i.val]'(by rw [rows_length]; exact i.isLt)

set_option maxRecDepth 16384 in
theorem ofFn_row : List.ofFn row = rows := by
  apply List.ext_getElem
  · exact List.length_ofFn.trans rows_length.symm
  · intro i hi hj
    simp only [List.getElem_ofFn, row]

private theorem sum_rows (f : Nat × Nat → Nat) :
    (∑ i : Fin 300, f (row i)) = (rows.map f).sum := by
  rw [← Fin.sum_ofFn]
  change (List.ofFn (f ∘ row)).sum = _
  rw [← List.map_ofFn, ofFn_row]

/-- The left and right bands increase. The middle band alternates two
decreasing vertical bands. -/
private def rankValue (i : Nat) : Nat :=
  if i < 75 then 75+2*i
  else if i < 225 then
    if (i-75)%2 = 0 then 299-(i-75)/2 else 74-(i-75)/2
  else 76+2*(i-225)

private def rankIndex (y : Nat) : Nat :=
  if y < 75 then 224-2*y
  else if y < 225 then
    if (y-75)%2 = 0 then (y-75)/2 else 225+(y-76)/2
  else 75+2*(299-y)

private theorem rank_bound (i : Fin 300) : rankValue i.val < 300 := by
  have hi := i.isLt
  unfold rankValue
  split_ifs <;> omega

private theorem index_bound (i : Fin 300) : rankIndex i.val < 300 := by
  have hi := i.isLt
  unfold rankIndex
  split_ifs <;> omega

def perm : Equiv.Perm (Fin 300) where
  toFun i := ⟨rankValue i, rank_bound i⟩
  invFun i := ⟨rankIndex i, index_bound i⟩
  left_inv i := by
    apply Fin.ext
    have hi := i.isLt
    change rankIndex (rankValue i.val) = i.val
    unfold rankIndex rankValue
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    have hi := i.isLt
    change rankValue (rankIndex i.val) = i.val
    unfold rankValue rankIndex
    split_ifs <;> omega

set_option maxRecDepth 16384 in
private theorem row_ranks : List.ofFn (fun i : Fin 300 => rankValue i.val) =
    rows.map Prod.fst := by decide +kernel

theorem perm_val (i : Fin 300) : (perm i).val = (row i).1 := by
  have ht := row_ranks
  rw [← ofFn_row, List.map_ofFn] at ht
  exact congrFun (List.ofFn_injective ht) i

set_option maxRecDepth 16384 in
private theorem total_nat : (∑ i : Fin 300, (row i).2) = 512 := by
  rw [sum_rows Prod.snd]
  decide +kernel

set_option maxRecDepth 16384 in
private theorem fourth_nat : (∑ i : Fin 300, (row i).2^4) = 12448000 := by
  rw [sum_rows (fun r => r.2^4)]
  decide +kernel

def template : Template 300 where
  perm := perm
  w i := ((row i).2 : ℝ)/512
  nonneg i := by positivity
  total := by
    rw [← Finset.sum_div]
    have h : (∑ i : Fin 300, ((row i).2 : ℝ)) = 512 := by exact_mod_cast total_nat
    rw [h]
    norm_num

theorem fourth_template : fourth template = 12448000/(512:ℝ)^4 := by
  unfold fourth
  change (∑ i : Fin 300, (((row i).2 : ℝ)/512)^4) = _
  simp_rw [div_pow, ← Nat.cast_pow]
  rw [← Finset.sum_div, ← Nat.cast_sum, fourth_nat]
  norm_num

private theorem weight_lt_nat (i : Fin 300) : (row i).2 < 512 := by
  have check : rows.all (fun p => decide (p.2 < 512)) = true := by decide +kernel
  have hmem : row i ∈ rows := List.getElem_mem _
  exact of_decide_eq_true (List.all_eq_true.mp check _ hmem)

theorem weight_lt_one (i : Fin 300) : template.w i < 1 := by
  change ((row i).2 : ℝ)/512 < 1
  rw [div_lt_one (by norm_num : 0 < (512:ℝ))]
  exact_mod_cast weight_lt_nat i

end RunTemplate


namespace RunTemplate

private abbrev Entry := Nat × Nat

private def lastWeight (a b : Nat) (d : Entry) :=
  if a < d.1 ∧ d.1 < b then d.2 else 0

private def lastPair (a b : Nat) (c d : Entry) :=
  if c.1 < a then c.2 * lastWeight a b d else 0

private def lastTriple (a : Nat) (b c d : Entry) :=
  if a < b.1 then b.2 * lastPair a b.1 c d else 0

private def fourWeight (a b c d : Entry) := a.2 * lastTriple a.1 b c d

/-- Both suffix counts are maintained in a single scan. The first component
counts eligible fourth entries. The second counts ordered third/fourth pairs. -/
def suffixCounts (a b : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (0,0)
  | c :: cs =>
    let s := suffixCounts a b cs
    (lastWeight a b c + s.1, (if c.1 < a then c.2*s.1 else 0) + s.2)

def tripleCount (a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | b :: bs => (if a < b.1 then b.2*(suffixCounts a b.1 bs).2 else 0) + tripleCount a bs

def runScore : List (Nat × Nat) → Nat
  | [] => 0
  | a :: xs => a.2 * tripleCount a.1 xs + runScore xs

private def oneSum {n : Nat} (a b : Nat) (f : Fin n → Entry) :=
  ∑ d, lastWeight a b (f d)

private def twoSum {n : Nat} (a b : Nat) (f : Fin n → Entry) :=
  ∑ c, ∑ d, if c < d then lastPair a b (f c) (f d) else 0

private def threeSum {n : Nat} (a : Nat) (f : Fin n → Entry) :=
  ∑ b, ∑ c, ∑ d, if b < c ∧ c < d then lastTriple a (f b) (f c) (f d) else 0

private def fourSum {n : Nat} (f : Fin n → Entry) :=
  ∑ a, ∑ b, ∑ c, ∑ d, if a < b ∧ b < c ∧ c < d then fourWeight (f a) (f b) (f c) (f d) else 0

private theorem suffixCounts_eq (a b : Nat) (n : Nat) (f : Fin n → Entry) :
    suffixCounts a b (List.ofFn f) = (oneSum a b f, twoSum a b f) := by
  induction n with
  | zero => simp [oneSum,twoSum,suffixCounts]
  | succ n ih =>
    rw [List.ofFn_succ, suffixCounts, ih]
    apply Prod.ext
    · simp [oneSum,Fin.sum_univ_succ]
    · by_cases hc : (f 0).1 < a <;>
        simp [oneSum,twoSum,Fin.sum_univ_succ,lastPair,hc,Finset.mul_sum]

private theorem tripleCount_eq (a : Nat) (n : Nat) (f : Fin n → Entry) :
    tripleCount a (List.ofFn f) = threeSum a f := by
  induction n with
  | zero => simp [tripleCount,threeSum]
  | succ n ih =>
    rw [List.ofFn_succ,tripleCount,ih,suffixCounts_eq]
    by_cases hb : a < (f 0).1 <;>
      simp [threeSum,twoSum,Fin.sum_univ_succ,lastTriple,hb,Finset.mul_sum,mul_ite]

private theorem runScore_eq_weighted_occurrences (n : Nat) (f : Fin n → Nat × Nat) :
    runScore (List.ofFn f) = ∑ a, ∑ b, ∑ c, ∑ d,
      if a < b ∧ b < c ∧ c < d then fourWeight (f a) (f b) (f c) (f d) else 0 := by
  change runScore (List.ofFn f) = fourSum f
  induction n with
  | zero => simp [runScore,fourSum]
  | succ n ih =>
    rw [List.ofFn_succ,runScore,tripleCount_eq,ih]
    simp [fourSum,threeSum,Fin.sum_univ_succ,fourWeight,Finset.mul_sum,mul_ite]

private theorem runTerm (i j k l : Fin 300) :
    template.w i*template.w j*template.w k*template.w l*
      indicator (Occurs2413 template.perm i j k l) =
    ((if i < j ∧ j < k ∧ k < l then
      fourWeight (row i) (row j) (row k) (row l) else 0 : Nat) : ℝ)/(512:ℝ)^4 := by
  have hr (m n : Fin 300) : template.perm m < template.perm n ↔ (row m).1 < (row n).1 := by
    change (perm m).val < (perm n).val ↔ _
    rw [perm_val,perm_val]
  change (((row i).2 : ℝ)/512)*(((row j).2 : ℝ)/512)*(((row k).2 : ℝ)/512)*
    (((row l).2 : ℝ)/512)*indicator (Occurs2413 template.perm i j k l) = _
  simp only [Occurs2413,hr,indicator,fourWeight,lastTriple,lastPair,lastWeight]
  split_ifs <;> simp_all <;> first | omega | ring

theorem num_template_from_score (hs : runScore rows = 299841229) :
    num template = 24*299841229/(512:ℝ)^4 := by
  have h := runScore_eq_weighted_occurrences 300 row
  rw [ofFn_row,hs] at h
  rw [num_eq_weighted_count]
  simp_rw [runTerm]
  simp only [← Finset.sum_div, ← Nat.cast_sum]
  rw [← h]
  ring

end RunTemplate

namespace RunTemplate

/-! A binary range-sum tree gives an alternative evaluator for large integral
certificates. All keys of the run template are in the 9-bit range. -/

private inductive ScanBins where
  | nil
  | bin (payload : Nat × Nat) (lower upper : ScanBins)

private def ScanBins.total : ScanBins → Nat × Nat
  | .nil => (0,0)
  | .bin p _ _ => p

private def ScanBins.lower : ScanBins → ScanBins
  | .nil => .nil
  | .bin _ l _ => l

private def ScanBins.upper : ScanBins → ScanBins
  | .nil => .nil
  | .bin _ _ r => r

private def plusPayload (p q : Nat × Nat) := (p.1+q.1,p.2+q.2)

private def insertBin : Nat → Nat → Nat × Nat → ScanBins → ScanBins
  | 0, _, p, t => .bin (plusPayload t.total p) .nil .nil
  | h+1, v, p, t =>
    if v < 2^h then .bin (plusPayload t.total p) (insertBin h v p t.lower) t.upper
    else .bin (plusPayload t.total p) t.lower (insertBin h (v-2^h) p t.upper)

private def prefixBins : Nat → Nat → ScanBins → Nat × Nat
  | 0, _, _ => (0,0)
  | h+1, v, t =>
    if v < 2^h then prefixBins h v t.lower
    else plusPayload t.lower.total (prefixBins h (v-2^h) t.upper)

private theorem total_insert (h v : Nat) (p : Nat × Nat) (t : ScanBins) :
    (insertBin h v p t).total = plusPayload t.total p := by
  cases h with
  | zero => rfl
  | succ h => unfold insertBin; split <;> rfl

private theorem prefix_nil (h v : Nat) : prefixBins h v .nil = (0,0) := by
  induction h generalizing v with
  | zero => rfl
  | succ h ih =>
    by_cases hv : v < 2^h <;> simp [prefixBins,hv,ScanBins.lower,ScanBins.upper,ScanBins.total,ih,plusPayload]

private theorem prefix_insert (h v x : Nat) (p : Nat × Nat) (t : ScanBins)
    (hv : v < 2^h) (hx : x < 2^h) :
    prefixBins h x (insertBin h v p t) =
      if v < x then plusPayload (prefixBins h x t) p else prefixBins h x t := by
  induction h generalizing x v t with
  | zero =>
    simp only [pow_zero] at hv hx
    have hv0 : v=0 := by omega
    have hx0 : x=0 := by omega
    simp [prefixBins,hv0,hx0]
  | succ h ih =>
    rw [pow_succ] at hv hx
    by_cases vl : v < 2^h <;> by_cases xl : x < 2^h
    · simpa [insertBin,prefixBins,vl,xl,ScanBins.lower] using ih v x t.lower vl xl
    · have hvx : v < x := by omega
      simp [insertBin,prefixBins,vl,xl,hvx,ScanBins.lower,ScanBins.upper,total_insert,plusPayload,
        Nat.add_comm,Nat.add_left_comm]
    · have hvx : ¬ v < x := by omega
      simp [insertBin,prefixBins,vl,xl,hvx,ScanBins.lower]
    · have hv' : v-2^h < 2^h := by omega
      have hx' : x-2^h < 2^h := by omega
      have heq : v-2^h < x-2^h ↔ v < x := by omega
      have hi := ih (v-2^h) (x-2^h) t.upper hv' hx'
      by_cases hvx : v < x
      · have hsmall := heq.mpr hvx
        simp only [hsmall, ↓reduceIte] at hi
        simp only [insertBin,prefixBins,vl,xl,hvx,↓reduceIte]
        change plusPayload t.lower.total (prefixBins h (x-2^h) (insertBin h (v-2^h) p t.upper)) =
          plusPayload (plusPayload t.lower.total (prefixBins h (x-2^h) t.upper)) p
        rw [hi]
        simp only [plusPayload,Nat.add_assoc]
      · have hsmall : ¬ v-2^h < x-2^h := fun h => hvx (heq.mp h)
        simp only [hsmall, ↓reduceIte] at hi
        simp only [insertBin,prefixBins,vl,xl,hvx,↓reduceIte]
        exact congrArg (plusPayload t.lower.total) hi

private structure RangeState where
  lowMass : Nat
  bins : ScanBins
  triples : Nat

private def rangeStep (a : Nat) (c : Nat × Nat) (s : RangeState) : RangeState :=
  if c.1 < a then ⟨s.lowMass+c.2,s.bins,s.triples⟩
  else if a < c.1 then
    let p := prefixBins 9 c.1 s.bins
    ⟨s.lowMass,insertBin 9 c.1 (c.2,s.lowMass*c.2) s.bins,
      c.2*(s.lowMass*p.1-p.2)+s.triples⟩
  else s

private def rangeState (a : Nat) : List (Nat × Nat) → RangeState
  | [] => ⟨0,.nil,0⟩
  | c::cs => rangeStep a c (rangeState a cs)

/-- The triples with fixed first height a in the suffix. -/
def rangeTriple (a : Nat) (xs : List (Nat × Nat)) : Nat := (rangeState a xs).triples

private theorem range_invariant (a : Nat) (xs : List (Nat × Nat))
    (bounded : ∀ p ∈ xs, p.1 < 2^9) :
    (rangeState a xs).triples = tripleCount a xs ∧
    ∀ b < 2^9,
      let p := prefixBins 9 b (rangeState a xs).bins
      let q := suffixCounts a b xs
      p.1 = q.1 ∧ (rangeState a xs).lowMass*p.1 = p.2+q.2 := by
  induction xs with
  | nil => simp [rangeState,tripleCount,suffixCounts,prefix_nil]
  | cons c cs ih =>
    have hc : c.1 < 2^9 := bounded c (by simp)
    obtain ⟨ht, inv⟩ := ih (fun p hp => bounded p (List.mem_cons_of_mem c hp))
    let s := rangeState a cs
    change s.triples = tripleCount a cs at ht
    change ∀ b < 2^9, (prefixBins 9 b s.bins).1 = (suffixCounts a b cs).1 ∧
      s.lowMass*(prefixBins 9 b s.bins).1 = (prefixBins 9 b s.bins).2+(suffixCounts a b cs).2 at inv
    change (rangeStep a c s).triples = tripleCount a (c::cs) ∧
      ∀ b < 2^9, (prefixBins 9 b (rangeStep a c s).bins).1 = (suffixCounts a b (c::cs)).1 ∧
        (rangeStep a c s).lowMass*(prefixBins 9 b (rangeStep a c s).bins).1 =
          (prefixBins 9 b (rangeStep a c s).bins).2+(suffixCounts a b (c::cs)).2
    by_cases hl : c.1 < a
    · have hh : ¬ a < c.1 := Nat.not_lt.mpr hl.le
      constructor
      · simpa [rangeStep,tripleCount,hl,hh] using ht
      · intro b hb
        obtain ⟨hD,hB⟩ := inv b hb
        simp only [rangeStep,ite_eq_left hl,suffixCounts,lastWeight,hh,false_and,ite_false,zero_add]
        refine ⟨hD,?_⟩
        rw [Nat.add_mul,hB,hD]
        omega
    · by_cases hh : a < c.1
      · have hB := (inv c.1 hc).2
        have hd : s.lowMass*(prefixBins 9 c.1 s.bins).1-(prefixBins 9 c.1 s.bins).2 =
            (suffixCounts a c.1 cs).2 := by omega
        constructor
        · simp [rangeStep,tripleCount,hl,hh,hd,ht]
        · intro b hb
          obtain ⟨hD,hB⟩ := inv b hb
          have he := prefix_insert 9 c.1 b (c.2,s.lowMass*c.2) s.bins hc hb
          simp only [rangeStep,ite_eq_right hl,ite_eq_left hh,suffixCounts,lastWeight,zero_add]
          rw [he]
          by_cases hcb : c.1 < b
          · simp only [hh,hcb,true_and,↓reduceIte,plusPayload]
            constructor
            · rw [hD,Nat.add_comm]
            · rw [Nat.mul_add,hB]; omega
          · simpa [hcb,hh] using And.intro hD hB
      · constructor
        · simpa [rangeStep,tripleCount,hl,hh] using ht
        · intro b hb
          simpa [rangeStep,suffixCounts,lastWeight,hl,hh] using inv b hb

theorem rangeTriple_eq (a : Nat) (xs : List (Nat × Nat)) (hb : ∀ p ∈ xs, p.1 < 2^9) :
    rangeTriple a xs = tripleCount a xs := (range_invariant a xs hb).1

end RunTemplate


/-! ## The four-segment polygon certificates

Strip widths and heights are integers in units of the common denominator.
Each group (middle x or middle y) has probability one half. Conditional
on its group, a point in a strip has color masses A/(2q), B/(2q).
The seven fields below count sorted color words with their denominators
cleared. For a suffix of length j in the last strip, choose the j labelled
points in binomially many ways. Conditional on their common strip, sorting
the uniform coordinates preserves the independent color distribution. -/
namespace FourSegment

abbrev Vertex := Nat × Nat

def strips (nodes : List Vertex) : List Vertex :=
  nodes.zipWith (fun p r => (r.2 - p.2, 2 * (r.1 - p.1) - (r.2 - p.2))) nodes.tail

def admissible (q : Nat) (nodes : List Vertex) : Bool :=
  nodes.head? == some (0,0) && (nodes.getLast?.map Prod.fst) == some (q/2) &&
  (nodes.zipWith (fun p r => decide (p.1 < r.1 ∧ p.2 ≤ r.2 ∧
    r.2 - p.2 ≤ 2 * (r.1-p.1))) nodes.tail).all id

structure Counts where
  c0 : Nat := 0
  c1 : Nat := 0
  c01 : Nat := 0
  c10 : Nat := 0
  c010 : Nat := 0
  c101 : Nat := 0
  c0101 : Nat := 0

def addStrip (h : Counts) (s : Vertex) : Counts :=
  let a := s.1
  let b := s.2
  { c0 := h.c0 + a
    c1 := h.c1 + b
    c01 := h.c01 + 2*h.c0*b + a*b
    c10 := h.c10 + 2*h.c1*a + b*a
    c010 := h.c010 + 3*h.c01*a + 3*h.c0*b*a + a*b*a
    c101 := h.c101 + 3*h.c10*b + 3*h.c1*a*b + b*a*b
    c0101 := h.c0101 + 4*h.c010*b + 6*h.c01*a*b + 4*h.c0*b*a*b + a*b*a*b }

/-- Read off vertical coordinates from left to right for two sorted color words.
The left and right bands preserve y-order. Within the middle x-band, each
color decreases, and color 1 is above every point of color 0. -/
def values (w z : List Bool) : List Nat :=
  let side := z.zipIdx
  let mid := w.zipIdx
  (side.filterMap fun (c,i) => if c then some (10+i) else none) ++
    (mid.map fun (c,i) => (if c then 25 else 5) - i) ++
    (side.filterMap fun (c,i) => if c then none else some (10+i))

def success (w z : List Bool) : Bool :=
  match values w z with
  | [a,b,c,d] => decide (c < a ∧ a < d ∧ d < b)
  | _ => false

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def successfulPairs : List (List Bool × List Bool) :=
  (List.range 5).flatMap fun k =>
    ((words k).flatMap fun w => (words (4-k)).map fun z => (w,z)).filter
      (fun p => success p.1 p.2)

theorem seven_color_pairs : successfulPairs =
    [([], [false,true,false,true]), ([false], [true,false,true]),
     ([true], [false,true,false]), ([true,false], [true,false]),
     ([false,true,false], [false]), ([true,false,true], [true]),
     ([false,true,false,true], [])] := by decide

def crossCount (nodes : List Vertex) : Nat :=
  let half := strips nodes
  let h := (half ++ half.reverse.map Prod.swap).foldl addStrip {}
  2*h.c0101 + 4*(h.c0+h.c1)*(h.c010+h.c101) + 6*h.c10^2

/-- Four rotations of each pure strip have mass (strip width)/(2q). -/
def pureFourth (nodes : List Vertex) : Nat :=
  ((strips nodes).map fun s =>
    if s.1 = 0 ∨ s.2 = 0 then ((s.1+s.2)/2)^4 else 0).sum

def rateDen (q : Nat) (nodes : List Vertex) : Nat :=
  64 * (4*q^4 - pureFourth nodes)

def polygonRate (q : Nat) (nodes : List Vertex) : ℚ :=
  (crossCount nodes : ℚ) / rateDen q nodes

def fiveVertices : List Vertex :=
  [(0,0), (165,0), (175,20), (337,152), (500,305)]

def sixtyEightVertices : List Vertex :=
  [(0,0), (164580,0), (174330,19500), (174494,19500),
   (179580,23364), (184666,27246), (189752,31147), (194838,35065),
   (199924,39003), (205010,42958), (210096,46932), (215182,50924),
   (220268,54935), (225354,58964), (230440,63012), (235526,67079),
   (240612,71164), (245698,75268), (250784,79390), (255870,83532),
   (260956,87692), (266042,91871), (271128,96069), (276214,100286),
   (281300,104522), (286386,108777), (291472,113051), (296558,117344),
   (301644,121656), (306730,125987), (311816,130338), (316902,134707),
   (321988,139096), (327074,143505), (332160,147932), (337247,152380),
   (342333,156846), (347419,161332), (352505,165837), (357591,170361),
   (362677,174905), (367763,179469), (372849,184052), (377935,188655),
   (383021,193277), (388107,197918), (393193,202580), (398279,207261),
   (403365,211961), (408451,216682), (413537,221421), (418623,226181),
   (423709,230960), (428795,235759), (433881,240578), (438967,245417),
   (444053,250275), (449139,255153), (454225,260051), (459311,264968),
   (464397,269906), (469483,274863), (474569,279840), (479655,284837),
   (484741,289854), (489827,294890), (494913,299946), (500000,305023)]

set_option maxRecDepth 16384 in
theorem five_admissible : admissible 1000 fiveVertices = true := by decide

set_option maxRecDepth 16384 in
theorem five_cross_count : crossCount fiveVertices = 26808156056640 := by decide

set_option maxRecDepth 16384 in
theorem five_rate_den : rateDen 1000 fiveVertices = 255952562520000 := by decide

theorem five_vertex_rate : polygonRate 1000 fiveVertices =
    27925162559 / 266617252625 := by
  unfold polygonRate
  rw [five_cross_count, five_rate_den]
  norm_num

set_option maxRecDepth 16384 in
theorem sixtyEight_admissible : admissible 1000000 sixtyEightVertices = true := by decide

set_option maxRecDepth 16384 in
theorem sixtyEight_cross_count : crossCount sixtyEightVertices = 26808510284609777785414336 := by decide

set_option maxRecDepth 16384 in
theorem sixtyEight_rate_den : rateDen 1000000 sixtyEightVertices = 255953043733891029337291776 := by decide

theorem sixtyEight_vertex_rate : polygonRate 1000000 sixtyEightVertices =
    418882973197027777897099 / 3999266308342047333395184 := by
  unfold polygonRate
  rw [sixtyEight_cross_count, sixtyEight_rate_den]
  norm_num

end FourSegment


namespace FourSegment

/-- Cleared conditional mass of a specified ordered color word in one strip.
Sorting the continuous coordinates within a strip leaves the colors iid. -/
def stripWeight (s : Vertex) : List Bool → Nat
  | [] => 1
  | c :: w => (if c then s.2 else s.1) * stripWeight s w

/-- Split the sorted word into old-strip and new-strip samples. The
binomial factor chooses the labels of the samples lying in the new strip. -/
def wordStep (P : List Bool → Nat) (s : Vertex) (w : List Bool) : Nat :=
  ((List.range (w.length+1)).map fun j =>
    w.length.choose j * P (w.take (w.length-j)) *
      stripWeight s (w.drop (w.length-j))).sum

def wordCounts (bands : List Vertex) : List Bool → Nat :=
  bands.foldl wordStep (fun w => if w.isEmpty then 1 else 0)

/-- The seven nonempty words needed to count all successful color pairs. -/
def represents (P : List Bool → Nat) (h : Counts) : Prop :=
  P [] = 1 ∧ P [false] = h.c0 ∧ P [true] = h.c1 ∧
  P [false,true] = h.c01 ∧ P [true,false] = h.c10 ∧
  P [false,true,false] = h.c010 ∧ P [true,false,true] = h.c101 ∧
  P [false,true,false,true] = h.c0101

private theorem represents_step (P : List Bool → Nat) (h : Counts)
    (s : Vertex) (hp : represents P h) : represents (wordStep P s) (addStrip h s) := by
  rcases hp with ⟨hE,h0,h1,h01,h10,h010,h101,h0101⟩
  unfold represents
  repeat' apply And.intro
  all_goals simp [wordStep, List.range_succ, stripWeight, Nat.choose, addStrip,
    hE,h0,h1,h01,h10,h010,h101,h0101]
  all_goals ring

private theorem represents_fold (bands : List Vertex) (P : List Bool → Nat) (h : Counts)
    (hp : represents P h) :
    represents (bands.foldl wordStep P) (bands.foldl addStrip h) := by
  induction bands generalizing P h with
  | nil => exact hp
  | cons s t ih => exact ih _ _ (represents_step P h s hp)

def bandList (nodes : List Vertex) : List Vertex :=
  let half := strips nodes
  half ++ half.reverse.map Prod.swap

/-- Direct enumeration of all middle-x/middle-y allocations, weighted by
the count of labelled samples inducing each sorted color word. The cleared
denominator is 16 * (2*q)^4. -/
def successfulSampleCount (nodes : List Vertex) : Nat :=
  let P := wordCounts (bandList nodes)
  (successfulPairs.map fun (w,z) => (4 : Nat).choose w.length * P w * P z).sum

theorem crossCount_eq_successfulSampleCount (nodes : List Vertex) :
    crossCount nodes = successfulSampleCount nodes := by
  let h := (bandList nodes).foldl addStrip {}
  let P := wordCounts (bandList nodes)
  have init : represents (fun w => if w.isEmpty then 1 else 0) {}  := by unfold represents; decide
  have rep : represents P h := represents_fold _ _ _ init
  rcases rep with ⟨hE,h0,h1,h01,h10,h010,h101,h0101⟩
  change 2*h.c0101 + 4*(h.c0+h.c1)*(h.c010+h.c101) + 6*h.c10^2 =
    (successfulPairs.map fun (w,z) => (4 : Nat).choose w.length * P w * P z).sum
  rw [seven_color_pairs]
  simp [Nat.choose,hE,h0,h1,h10,h010,h101,h0101]
  ring

end FourSegment


namespace FourSegment

/-- A box projects to an interval, so its membership indicators have no
internal gap in either coordinate order. -/
def noGaps (a b c d : Bool) : Prop :=
  (a = true → c = true → b = true) ∧
  (a = true → d = true → b = true ∧ c = true) ∧
  (b = true → d = true → c = true)

theorem strip_noGaps (l r x₁ x₂ x₃ x₄ : ℝ)
    (h₁ : x₁ ≤ x₂) (h₂ : x₂ ≤ x₃) (h₃ : x₃ ≤ x₄) :
    noGaps (decide (l ≤ x₁ ∧ x₁ ≤ r)) (decide (l ≤ x₂ ∧ x₂ ≤ r))
      (decide (l ≤ x₃ ∧ x₃ ≤ r)) (decide (l ≤ x₄ ∧ x₄ ≤ r)) := by
  simp only [noGaps, decide_eq_true_eq]
  exact ⟨fun hx hz => ⟨hx.1.trans h₁, h₂.trans hz.2⟩,
    fun hx hw => ⟨⟨hx.1.trans h₁, h₂.trans (h₃.trans hw.2)⟩,
      ⟨hx.1.trans (h₁.trans h₂), h₃.trans hw.2⟩⟩,
    fun hy hw => ⟨hy.1.trans h₂, h₃.trans hw.2⟩⟩

/-- The x-order is a,b,c,d and the y-order is c,a,d,b. -/
theorem box_dichotomy (a b c d : Bool) (hx : noGaps a b c d)
    (hy : noGaps c a d b) :
    [a,b,c,d].count true ≤ 1 ∨ a = true ∧ b = true ∧ c = true ∧ d = true := by
  revert hx hy
  cases a <;> cases b <;> cases c <;> cases d <;> unfold noGaps <;> decide

structure Rect where
  left : Nat
  right : Nat
  bottom : Nat
  top : Nat

def rotPoint (q k : Nat) (p : Vertex) : Vertex :=
  match k % 4 with
  | 0 => p
  | 1 => (4*q-p.2,p.1)
  | 2 => (4*q-p.1,4*q-p.2)
  | _ => (p.2,4*q-p.1)

/-- Coordinates are in units of 1/(4q). -/
def armBox (q k u v : Nat) : Rect :=
  let p := rotPoint q k (q+2*u,q-u)
  let r := rotPoint q k (q+2*v,q-v)
  ⟨min p.1 r.1, max p.1 r.1, min p.2 r.2, max p.2 r.2⟩

def nodePairs (nodes : List Vertex) := nodes.zip nodes.tail

/-- Positive-mass pieces of the four arms, with mass numerator over 4q. -/
def pieces (q : Nat) (nodes : List Vertex) : List (Rect × Nat) :=
  let reflected := (nodes.dropLast.reverse).map fun p => (q-p.1,q-2*p.1+p.2)
  (nodePairs (nodes ++ reflected)).flatMap fun (l,r) =>
    if l.2 < r.2 then (List.range 4).map fun k => (armBox q k l.1 r.1,r.2-l.2)
    else []

/-- Four isolated rectangles for each maximal pure interval in the certificate.
The slope-zero intervals use the opposite arm with its reversed parameter. -/
def boxes (q : Nat) (nodes : List Vertex) : List Rect :=
  (nodePairs nodes).flatMap fun (l,r) =>
    if l.2 = r.2 then
      (List.range 4).map fun k => armBox q (2+k) (q-r.1) (q-l.1)
    else if r.2-l.2 = 2*(r.1-l.1) then
      (List.range 4).map fun k => armBox q k l.1 r.1
    else []

def overlaps (box piece : Rect) : Bool :=
  decide (piece.left < box.right ∧ box.left < piece.right)

def separated (a b : Rect) : Bool := decide
  ((a.right ≤ b.left ∨ b.right ≤ a.left) ∧ (a.top ≤ b.bottom ∨ b.top ≤ a.bottom))

/-- An occupied piece meets either both projections or neither. In the
former case its entire bounding rectangle lies in the recursion box. -/
def aligned (box piece : Rect) : Bool :=
  if overlaps box piece then decide
    (box.left ≤ piece.left ∧ piece.right ≤ box.right ∧
     box.bottom ≤ piece.bottom ∧ piece.top ≤ box.top ∧
     piece.bottom < box.top ∧ box.bottom < piece.top)
  else decide (piece.top ≤ box.bottom ∨ box.top ≤ piece.bottom)

def isolated (q : Nat) (nodes : List Vertex) : Bool :=
  let bs := boxes q nodes
  let ps := pieces q nodes
  bs.zipIdx.all (fun (b,i) => (bs.drop (i+1)).all (separated b) &&
    ps.all (fun p => aligned b p.1))

def boxMasses (q : Nat) (nodes : List Vertex) : List Nat :=
  let ps := pieces q nodes
  (boxes q nodes).map fun b =>
    (ps.filterMap fun p => if overlaps b p.1 then some p.2 else none).sum

set_option maxRecDepth 16384 in
theorem five_geometry :
    isolated 1000 fiveVertices = true ∧
    boxMasses 1000 fiveVertices = [330,330,330,330,20,20,20,20] := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem sixtyEight_geometry :
    isolated 1000000 sixtyEightVertices = true ∧
    boxMasses 1000000 sixtyEightVertices =
      [329160,329160,329160,329160,19500,19500,19500,19500,328,328,328,328] := by decide

/-- In level k a successful sample has stayed in a common box for k
successive levels and realizes the base pattern in the next level.
All levels use independent copies. This counts the disjoint first-hit
events. Four points that share no box retain their base pattern. -/
noncomputable def levelSuccess (q : Nat) (nodes : List Vertex) (k : Nat) : ℝ :=
  let den : ℝ := ((4*q)^4 : ℕ)
  let retry : ℝ := (((boxMasses q nodes).map (· ^ 4)).sum : Nat) / den
  (successfulSampleCount nodes : ℝ) / den * retry^k

private theorem levelSuccess_hasSum (q : Nat) (nodes : List Vertex)
    (hq : 0 < q)
    (h : ((boxMasses q nodes).map (· ^ 4)).sum < (4*q)^4) :
    HasSum (levelSuccess q nodes)
      ((crossCount nodes : ℝ) / ((↑((4*q)^4 : ℕ) : ℝ) -
        (((boxMasses q nodes).map (· ^ 4)).sum : Nat))) := by
  let D : ℝ := ((4*q)^4 : ℕ)
  let S : ℝ := (((boxMasses q nodes).map (· ^ 4)).sum : Nat)
  have hD : 0 < D := by dsimp [D]; positivity
  have hS : S < D := by dsimp only [S,D]; exact_mod_cast h
  have hn : 0 ≤ S/D := by dsimp [S, D]; positivity
  have hh := (hasSum_geometric_of_lt_one hn ((div_lt_one hD).mpr hS)).mul_left
    ((crossCount nodes : ℝ)/D)
  unfold levelSuccess
  rw [← crossCount_eq_successfulSampleCount]
  change HasSum (fun k : Nat => (crossCount nodes : ℝ)/D*(S/D)^k)
    ((crossCount nodes : ℝ)/(D-S))
  convert hh using 1
  have hdif : 1-S/D ≠ 0 := (sub_pos.mpr ((div_lt_one hD).mpr hS)).ne'
  field_simp [hD.ne', hdif, (sub_pos.mpr hS).ne']

theorem five_limiting_density : HasSum (levelSuccess 1000 fiveVertices)
    (27925162559 / 266617252625) := by
  have m := five_geometry.2
  have h := levelSuccess_hasSum 1000 fiveVertices (by decide) (by rw [m]; decide)
  rw [five_cross_count, m] at h
  convert h using 1
  norm_num

theorem sixtyEight_limiting_density : HasSum (levelSuccess 1000000 sixtyEightVertices)
    (418882973197027777897099 / 3999266308342047333395184) := by
  have m := sixtyEight_geometry.2
  have h := levelSuccess_hasSum 1000000 sixtyEightVertices (by decide) (by rw [m]; decide)
  rw [sixtyEight_cross_count, m] at h
  convert h using 1
  norm_num

end FourSegment


namespace FourSegment

/-- One independent color atom for each prescribed letter, in sorted order
within a single strip. The actual atoms are distinguishable. -/
def SuffixChoices (s : Vertex) : List Bool → Type
  | [] => Unit
  | c :: w => Fin (if c then s.2 else s.1) × SuffixChoices s w

instance suffixChoicesFintype (s : Vertex) (w : List Bool) : Fintype (SuffixChoices s w) := by
  induction w with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons c w ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Fin (if c then s.2 else s.1) × SuffixChoices s w))

private theorem suffixChoices_card (s : Vertex) (w : List Bool) :
    Fintype.card (SuffixChoices s w) = stripWeight s w := by
  induction w with
  | nil => exact Fintype.card_unit
  | cons c w ih =>
    change Fintype.card (Fin (if c then s.2 else s.1) × SuffixChoices s w) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih]
    rfl

/-- Choose the actual labelled indices in the new strip. Indices outside
this subset retain their relative order in the old-strip assignment. -/
abbrev LabelPick (n j : Nat) := ↥((Finset.univ : Finset (Fin n)).powersetCard j)

abbrev AssignedStep (Old : List Bool → Type) (s : Vertex) (w : List Bool) :=
  (j : Fin (w.length+1)) × LabelPick w.length j.val ×
    Old (w.take (w.length-j.val)) × SuffixChoices s (w.drop (w.length-j.val))

private theorem fin_sum_list (n : Nat) (f : Nat → Nat) :
    (∑ i : Fin n, f i.val) = ((List.range n).map f).sum := by
  rw [← Finset.sum_range]
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, List.range_succ, ih]

/-- The dynamic program counts labelled outcomes of the independent draws.
Each choice of the new labels is followed by one old assignment and one
atom per new label. No permutation factor is needed inside a strip because
colors there are iid independently of the coordinate ranking. -/
theorem wordStep_cardinality (Old : List Bool → Type) [∀ w, Fintype (Old w)]
    (s : Vertex) (w : List Bool) :
    Fintype.card (AssignedStep Old s w) =
      wordStep (fun u => Fintype.card (Old u)) s w := by
  simp only [AssignedStep, Fintype.card_sigma, Fintype.card_prod, LabelPick,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    suffixChoices_card, wordStep, ← Nat.mul_assoc]
  exact fin_sum_list (w.length+1) (fun j =>
    w.length.choose j * Fintype.card (Old (w.take (w.length-j))) *
      stripWeight s (w.drop (w.length-j)))

/-- A complete sample history with specified sorted color word. The latest
strip is at the head, so earlier histories correspond to the tail. -/
def StripHistory : List Vertex → List Bool → Type
  | [], [] => Unit
  | [], _::_ => Empty
  | s::ss, w => AssignedStep (StripHistory ss) s w

instance historyFintype (ss : List Vertex) (w : List Bool) : Fintype (StripHistory ss w) := by
  induction ss generalizing w with
  | nil => cases w with
    | nil => exact inferInstanceAs (Fintype Unit)
    | cons c w => exact inferInstanceAs (Fintype Empty)
  | cons s ss ih =>
    letI : ∀ u, Fintype (StripHistory ss u) := ih
    exact inferInstanceAs (Fintype (AssignedStep (StripHistory ss) s w))

theorem stripHistory_card (ss : List Vertex) (w : List Bool) :
    Fintype.card (StripHistory ss w) = wordCounts ss.reverse w := by
  induction ss generalizing w with
  | nil =>
    cases w with
    | nil => exact Fintype.card_unit
    | cons c w => exact Fintype.card_empty
  | cons s ss ih =>
    change Fintype.card (AssignedStep (StripHistory ss) s w) = _
    rw [wordStep_cardinality, show (fun u => Fintype.card (StripHistory ss u)) =
      wordCounts ss.reverse from funext ih]
    simp [wordCounts, List.foldl_append]

/-- A successful four-point assignment includes the labels in the middle-x
group and an independent strip history for each of the two groups. -/
abbrev SuccessfulAssignment (nodes : List Vertex) :=
  (p : ↥successfulPairs.toFinset) × LabelPick 4 p.val.1.length ×
    StripHistory (bandList nodes).reverse p.val.1 ×
    StripHistory (bandList nodes).reverse p.val.2

theorem successfulAssignment_card (nodes : List Vertex) :
    Fintype.card (SuccessfulAssignment nodes) = successfulSampleCount nodes := by
  have hn : successfulPairs.Nodup := by rw [seven_color_pairs]; decide
  simp only [SuccessfulAssignment, Fintype.card_sigma, Fintype.card_prod, LabelPick,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    stripHistory_card, List.reverse_reverse, successfulSampleCount, ← Nat.mul_assoc]
  let f := fun p : List Bool × List Bool => (4 : Nat).choose p.1.length *
    wordCounts (bandList nodes) p.1 * wordCounts (bandList nodes) p.2
  exact (Finset.sum_coe_sort successfulPairs.toFinset f).trans (List.sum_toFinset f hn)

theorem five_labelled_count : Fintype.card (SuccessfulAssignment fiveVertices) =
    26808156056640 := by
  rw [successfulAssignment_card, ← crossCount_eq_successfulSampleCount, five_cross_count]

theorem sixtyEight_labelled_count : Fintype.card (SuccessfulAssignment sixtyEightVertices) =
    26808510284609777785414336 := by
  rw [successfulAssignment_card, ← crossCount_eq_successfulSampleCount, sixtyEight_cross_count]

/-- The disjoint sum distinguishes boxes of the same mass. Four labels in
one box choose their atom indices independently. -/
def RetryChoice : List Nat → Type
  | [] => Empty
  | m::ms => (Fin 4 → Fin m) ⊕ RetryChoice ms

instance retryChoiceFintype (ms : List Nat) : Fintype (RetryChoice ms) := by
  induction ms with
  | nil => exact inferInstanceAs (Fintype Empty)
  | cons m ms ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((Fin 4 → Fin m) ⊕ RetryChoice ms))

private theorem retryChoice_card (ms : List Nat) :
    Fintype.card (RetryChoice ms) = (ms.map (· ^ 4)).sum := by
  induction ms with
  | nil => exact Fintype.card_empty
  | cons m ms ih =>
    change Fintype.card ((Fin 4 → Fin m) ⊕ RetryChoice ms) = _
    rw [Fintype.card_sum, Fintype.card_pi_const, Fintype.card_fin, ih]
    rfl

abbrev FirstHitAssignment (q : Nat) (nodes : List Vertex) (k : Nat) :=
  (Fin k → RetryChoice (boxMasses q nodes)) × SuccessfulAssignment nodes

/-- k independent common-box draws followed by a successful draw. Each
trial has denominator (4q)^4 in the common integer coordinates. -/
theorem firstHitAssignment_probability (q : Nat) (nodes : List Vertex) (k : Nat) :
    (Fintype.card (FirstHitAssignment q nodes k) : ℝ) / (4*(q : ℝ))^(4*(k+1)) =
      levelSuccess q nodes k := by
  rw [show Fintype.card (FirstHitAssignment q nodes k) =
      Fintype.card (RetryChoice (boxMasses q nodes))^k *
      Fintype.card (SuccessfulAssignment nodes) by
    unfold FirstHitAssignment
    rw [Fintype.card_prod, Fintype.card_pi_const]]
  rw [retryChoice_card, successfulAssignment_card]
  unfold levelSuccess
  push_cast
  rw [pow_mul, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_pow, inv_pow]
  ring

theorem five_first_hit_density :
    HasSum (fun k : Nat => (Fintype.card (FirstHitAssignment 1000 fiveVertices k) : ℝ) /
      (4*(1000 : ℝ))^(4*(k+1))) (27925162559 / 266617252625) := by
  convert five_limiting_density using 1
  funext k
  exact firstHitAssignment_probability 1000 fiveVertices k

theorem sixtyEight_first_hit_density :
    HasSum (fun k : Nat => (Fintype.card (FirstHitAssignment 1000000 sixtyEightVertices k) : ℝ) /
      (4*(1000000 : ℝ))^(4*(k+1))) (418882973197027777897099 / 3999266308342047333395184) := by
  convert sixtyEight_limiting_density using 1
  funext k
  exact firstHitAssignment_probability 1000000 sixtyEightVertices k

end FourSegment

/-! The parameters and the normalization equation on page 315 are incompatible,
even if just the first seven decimal places of the two parameters are used. -/
section PublishedNormalization
open MeasureTheory
private noncomputable abbrev psRadius : ℝ := 130553085 / 100000000
private noncomputable abbrev psCut : ℝ := 14909031 / 100000000

private noncomputable def psMinorant (t : ℝ) : ℝ :=
  let u := 1/2 - t
  psRadius - 1 - u + u^2/(2*psRadius) - u^4/(8*psRadius^3) + u^6/(18*psRadius^5)

private noncomputable def psPrimitive (t : ℝ) : ℝ :=
  let u := 1/2 - t
  (1-psRadius)*u + u^2/2 - u^3/(6*psRadius) + u^5/(40*psRadius^3) -
    u^7/(126*psRadius^5)

private theorem psPrimitive_deriv (t : ℝ) :
    HasDerivAt psPrimitive (psMinorant t) t := by
  have h := (hasDerivAt_id t).const_sub (1/2 : ℝ)
  have h₁ := ((h.const_mul (1-psRadius)).add ((h.pow 2).div_const 2)).sub
    ((h.pow 3).div_const (6*psRadius))
  have h₂ := (h₁.add ((h.pow 5).div_const (40*psRadius^3))).sub
    ((h.pow 7).div_const (126*psRadius^5))
  convert h₂ using 1 <;> first | rfl | (unfold psMinorant; dsimp; norm_num [psRadius]; ring)

private theorem psRootMinorant {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1/10) :
    (1 + x/2 - x^2/8 + x^3/18)^2 ≤ 1+x := by
  have ha : 0 ≤ 1/72 - 41*x/576 := by linarith
  have hb : 0 ≤ 1/72 - x/324 := by linarith
  have hc : 0 ≤ x^3*(1/72 - 41*x/576) + x^5*(1/72 - x/324) :=
    add_nonneg (mul_nonneg (pow_nonneg h₀ _) ha) (mul_nonneg (pow_nonneg h₀ _) hb)
  linarith only [show 1 + x - (1 + x/2 - x^2/8 + x^3/18)^2 =
    x^3*(1/72 - 41*x/576) + x^5*(1/72 - x/324) by ring, hc]

/-- No continuous CDF satisfies the join, mixed-arc and area equations on
page 315 in the numerical parameter ranges printed there. -/
theorem published_parameters_inconsistent (a b J : ℝ) (F : ℝ → ℝ)
    (ha₀ : 14861089/100000000 ≤ a) (ha₁ : a ≤ 14861090/100000000)
    (hb₀ : 14909030/100000000 ≤ b) (hb₁ : b ≤ 14909031/100000000)
    (hF : Continuous F) (hn : ∀ t, 0 ≤ F t)
    (hJ : J = ∫ t in (0:ℝ)..1/2, F t)
    (hjoin : F b = 2*(b-a))
    (harc : ∀ t ∈ Set.Icc b (1/2 : ℝ),
      F t = t-3/2 + Real.sqrt ((t-1/2)^2 + 3/2 + 4*J)) : False := by
  have hJn : 0 ≤ J := by
    rw [hJ]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun t _ => hn t)
  have hj := harc b ⟨le_rfl, hb₁.trans (by norm_num [psCut])⟩
  have hs := Real.sq_sqrt (show 0 ≤ (b-1/2)^2 + 3/2 + 4*J by positivity)
  have hsr : Real.sqrt ((b-1/2)^2 + 3/2 + 4*J) = 2*(b-a)-b+3/2 := by linarith
  rw [hsr] at hs
  have hK : 3/2+4*J = (2-2*a)*(1+2*b-2*a) := by nlinarith only [hs]
  have hKlo : psRadius^2 ≤ 3/2+4*J := by
    rw [hK]
    calc
      psRadius^2 ≤ (2-2*(14861090/100000000:ℝ))*
          (1+2*(14909030/100000000:ℝ)-2*(14861090/100000000:ℝ)) := by norm_num [psRadius]
      _ ≤ _ := by apply mul_le_mul <;> linarith
  have hKup : J < 51102728/1000000000 := by
    have h : (2-2*a)*(1+2*b-2*a) ≤
        (2-2*(14861089/100000000:ℝ))*
          (1+2*(14909031/100000000:ℝ)-2*(14861089/100000000:ℝ)) := by
      apply mul_le_mul <;> linarith
    linarith only [hK,h]
  have hP : Continuous psMinorant := by unfold psMinorant; fun_prop
  have hmono : ∀ t ∈ Set.Icc psCut (1/2 : ℝ), psMinorant t ≤ F t := by
    intro t ht
    rw [harc t ⟨hb₁.trans ht.1, ht.2⟩]
    let u := 1/2-t
    let x := u^2/psRadius^2
    have hu : 0 ≤ u := by dsimp [u]; linarith [ht.2]
    have hv : u ≤ 36/100 := calc
      u = 1/2-t := rfl
      _ ≤ 1/2-psCut := sub_le_sub (le_refl _) ht.1
      _ ≤ 36/100 := by norm_num [psCut]
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hx' : x ≤ 1/10 := by
      dsimp [x]; norm_num [psRadius]; nlinarith [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 36/100+u by positivity)]
    have hr := psRootMinorant hx hx'
    have he : (psRadius * (1+x/2-x^2/8+x^3/18))^2 ≤ (t-1/2)^2+3/2+4*J := by
      have hm := mul_le_mul_of_nonneg_left hr (sq_nonneg psRadius)
      dsimp [x,u] at hm ⊢
      norm_num [psRadius] at hm hKlo ⊢
      nlinarith only [hm,hKlo]
    have h := Real.le_sqrt_of_sq_le he
    dsimp [psMinorant,x,u] at h ⊢
    norm_num [psRadius] at h ⊢
    nlinarith only [h]
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num [psCut] : psCut ≤ (1/2:ℝ))
    (hP.intervalIntegrable _ _) (hF.intervalIntegrable _ _) hmono
  have hj' := intervalIntegral.integral_mono_interval (μ := volume) (by norm_num [psCut] : (0:ℝ) ≤ psCut)
    (by norm_num [psCut] : psCut ≤ (1/2:ℝ)) (le_refl (1/2:ℝ))
    (Filter.Eventually.of_forall hn) (hF.intervalIntegrable _ _)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ Set.uIcc psCut (1/2 : ℝ)) => psPrimitive_deriv t)
    (hP.intervalIntegrable _ _)
  rw [hI] at hi
  have hL : (511028/10000000:ℝ) < psPrimitive (1/2) - psPrimitive psCut := by
    norm_num [psPrimitive,psRadius,psCut]
  linarith only [hL,hi,hj',hJ,hKup]

end PublishedNormalization

/-! Fix the printed endpoints as terminating decimals and impose continuity.
This reading specifies an actual distribution independently of the
incompatible equation identifying the curve parameter with the area. -/
section JoinedCurve
open MeasureTheory

noncomputable abbrev litA : ℝ := 14861089461296151506 / 10^20
noncomputable abbrev litB : ℝ := 14909030676438411460 / 10^20
private noncomputable abbrev litL : ℝ := litB-litA
private noncomputable abbrev litU : ℝ := 1/2-litB
private noncomputable abbrev litV : ℝ := 1+litU+2*litL
private noncomputable abbrev litK : ℝ := litV^2-litU^2
private noncomputable abbrev litC : ℝ := 9/4-3*litK/4
private noncomputable abbrev litDen : ℝ := 1-(litA^4+litL^4)/4
private noncomputable abbrev litSmall : ℝ := 130553087895/10^11
private noncomputable abbrev litBig : ℝ := 130553087896/10^11

private noncomputable def joinedArc (u : ℝ) := Real.sqrt (litK+u^2)-1-u
private noncomputable def joinedIntegrand (t y : ℝ) :=
  (3*t-3/4)*y + (3*t/2-9/4)*y^2-y^3/2
private noncomputable def joinedArea : ℝ :=
  litL^2 + ∫ u in (0:ℝ)..litU, joinedArc u

/-- Equation of Theorem 7.2, split into the linear ramp and the mixed arc
with coordinate u = 1/2 - t, then divided by the two-bubble denominator. -/
noncomputable def joinedPublishedRate : ℝ :=
  (3/32 + 3*joinedArea^2 +
     (∫ x in (0:ℝ)..litL, joinedIntegrand (litA+x) (2*x)) +
     (∫ u in (0:ℝ)..litU, joinedIntegrand (1/2-u) (joinedArc u)))/litDen

private noncomputable def arcModel (r c u : ℝ) := r*(1+(u^2/r^2)/2-(u^2/r^2)^2/8+c*(u^2/r^2)^3)-1-u
private noncomputable def modelPrimitive (r c u : ℝ) :=
  (r-1)*u-u^2/2+u^3/(6*r)-u^5/(40*r^3)+(c/(7*r^5))*u^7

private theorem arcModel_integral (r c U : ℝ) (hr : 0 < r) :
    (∫ u in (0:ℝ)..U, arcModel r c u) = modelPrimitive r c U := by
  have hh (u : ℝ) : HasDerivAt (modelPrimitive r c) (arcModel r c u) u := by
    have h := hasDerivAt_id u
    have h₁ := ((h.const_mul (r-1)).sub ((h.pow 2).div_const 2)).add
      ((h.pow 3).div_const (6*r))
    have h₂ := (h₁.sub ((h.pow 5).div_const (40*r^3))).add
      ((h.pow 7).const_mul (c/(7*r^5)))
    convert h₂ using 1 <;> first | rfl | (unfold arcModel; dsimp; field_simp [hr.ne']; ring)
  have hc : Continuous (arcModel r c) := by unfold arcModel; fun_prop
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u (_ : u ∈ Set.uIcc (0:ℝ) U) => hh u) (hc.intervalIntegrable _ _)
  simpa [modelPrimitive] using hI

private theorem rootLowerSquare {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 73/1000) :
    (1+x/2-x^2/8+19/320*x^3)^2 ≤ 1+x := by
  have ha : 0 ≤ 1/160-(3/40)*x := by linarith
  have hb : 0 ≤ 19/1280-(361/102400)*x := by linarith
  have hc := add_nonneg (mul_nonneg (pow_nonneg h₀ 3) ha) (mul_nonneg (pow_nonneg h₀ 5) hb)
  nlinarith only [hc]

private theorem rootUpperSquare {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    1+x ≤ (1+x/2-x^2/8+1/16*x^3)^2 := by
  have h := mul_nonneg (pow_nonneg h₀ 4) (show 0 ≤ 5/64-x/64 by linarith)
  nlinarith only [h,sq_nonneg (x^3/16)]

private theorem joinedArea_bounds :
    (5110315/100000000:ℝ) < joinedArea ∧ joinedArea < (5110324/100000000:ℝ) := by
  have hU : 0 ≤ litU := by norm_num [litU,litB]
  have hk (u : ℝ) (hu : u ∈ Set.Icc 0 litU) :
      u^2 ≤ litU^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ litU+u by linarith [hu.1])]
  have hcomp (u : ℝ) (hu : u ∈ Set.Icc 0 litU) :
      arcModel litSmall (19/320) u ≤ joinedArc u ∧
      joinedArc u ≤ arcModel litBig (1/16) u := by
    let x := u^2/litSmall^2
    let z := u^2/litBig^2
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hz : 0 ≤ z := by dsimp [z]; positivity
    have hx' : x ≤ 73/1000 := by
      dsimp [x]; apply (div_le_iff₀ (by norm_num [litSmall])).mpr
      exact (hk u hu).trans (by norm_num [litU,litB,litSmall])
    have hz' : z ≤ 1 := by
      dsimp [z]; apply (div_le_iff₀ (by norm_num [litBig])).mpr
      exact (hk u hu).trans (by norm_num [litU,litB,litBig])
    have hlo := mul_le_mul_of_nonneg_left (rootLowerSquare hx hx') (sq_nonneg litSmall)
    have hhi := mul_le_mul_of_nonneg_left (rootUpperSquare hz hz') (sq_nonneg litBig)
    have h1 : litSmall^2*x = u^2 := by dsimp [x]; field_simp [litSmall]
    have h2 : litBig^2*z = u^2 := by dsimp [z]; field_simp [litBig]
    have hk1 : litSmall^2 ≤ litK := by norm_num [litSmall,litK,litV,litU,litL,litA,litB]
    have hk2 : litK ≤ litBig^2 := by norm_num [litBig,litK,litV,litU,litL,litA,litB]
    rw [mul_add, mul_one, h1] at hlo
    rw [mul_add, mul_one, h2] at hhi
    have hsmall := Real.le_sqrt_of_sq_le (show
      (litSmall*(1+x/2-x^2/8+19/320*x^3))^2 ≤ litK+u^2 by
        rw [mul_pow]
        exact hlo.trans (add_le_add hk1 le_rfl))
    have hzsq : z^2 ≤ z := by nlinarith [mul_nonneg hz (sub_nonneg.mpr hz')]
    have hbig : Real.sqrt (litK+u^2) ≤ litBig*(1+z/2-z^2/8+1/16*z^3) := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · apply mul_nonneg (by norm_num [litBig]); nlinarith [pow_nonneg hz 3]
      · rw [mul_pow]
        exact (add_le_add hk2 (le_refl (u^2))).trans hhi
    exact ⟨sub_le_sub_right (sub_le_sub_right hsmall 1) u,
      sub_le_sub_right (sub_le_sub_right hbig 1) u⟩
  have hm (r c : ℝ) : Continuous (arcModel r c) := by unfold arcModel; fun_prop
  have hc : Continuous joinedArc := by unfold joinedArc; fun_prop
  have hlo := intervalIntegral.integral_mono_on (μ := volume) hU
    ((hm litSmall (19/320)).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    (fun u hu => (hcomp u hu).1)
  have hhi := intervalIntegral.integral_mono_on (μ := volume) hU
    (hc.intervalIntegrable _ _) ((hm litBig (1/16)).intervalIntegrable _ _)
    (fun u hu => (hcomp u hu).2)
  rw [arcModel_integral _ _ _ (by norm_num [litSmall])] at hlo
  rw [arcModel_integral _ _ _ (by norm_num [litBig])] at hhi
  unfold joinedArea
  constructor
  · exact lt_of_lt_of_le (b := litL^2 + modelPrimitive litSmall (19/320) litU)
      (by norm_num [modelPrimitive,litSmall,litL,litU,litA,litB]) (add_le_add_right hlo _)
  · exact lt_of_le_of_lt (b := litL^2 + modelPrimitive litBig (1/16) litU)
      (add_le_add_right hhi _) (by norm_num [modelPrimitive,litBig,litL,litU,litA,litB])

private noncomputable def mixedPrimitive (K C u : ℝ) :=
  -(u^4/4)-3*u^2/8-7*u/4+C*(u+u^2/2)+u*Real.sqrt (K+u^2)^3/4

private theorem mixedPrimitive_deriv (K u : ℝ) (hK : 0 < K) :
    HasDerivAt (mixedPrimitive K (9/4-3*K/4))
      (joinedIntegrand (1/2-u) (Real.sqrt (K+u^2)-1-u) -
        (9/4-3*K/4)*(Real.sqrt (K+u^2)-1-u)) u := by
  have h := hasDerivAt_id u
  have hp : 0 < K+u^2 := by positivity
  have hv := (((h.pow 2).const_add K).sqrt hp.ne')
  have h₁ := (((h.pow 4).div_const 4).neg.sub (((h.pow 2).const_mul 3).div_const 8)).sub
    ((h.const_mul 7).div_const 4)
  have h₂ := (h₁.add ((h.add ((h.pow 2).div_const 2)).const_mul (9/4-3*K/4))).add
    ((h.mul (hv.pow 3)).div_const 4)
  convert h₂ using 1 <;> try rfl
  unfold joinedIntegrand
  dsimp
  generalize hs : Real.sqrt (K+u^2) = v
  have h₀ : v ≠ 0 := hs ▸ (Real.sqrt_pos.mpr hp).ne'
  have hsq : v^2=K+u^2 := hs ▸ Real.sq_sqrt hp.le
  field_simp [h₀]
  rw [show K = v^2-u^2 by linarith only [hsq]]
  ring

private noncomputable def rampPrimitive (a x : ℝ) := (3*a-3/4)*x^2 + (2*a-1)*x^3+x^4/2

private theorem rampPrimitive_deriv (a x : ℝ) :
    HasDerivAt (rampPrimitive a) (joinedIntegrand (a+x) (2*x)) x := by
  have h := hasDerivAt_id x
  have h₁ := (((h.pow 2).const_mul (3*a-3/4)).add ((h.pow 3).const_mul (2*a-1))).add
    ((h.pow 4).div_const 2)
  convert h₁ using 1 <;> first | rfl | (unfold joinedIntegrand; dsimp; ring)

private noncomputable abbrev closedRateNumerator (j : ℝ) : ℝ :=
  3/32+3*j^2+rampPrimitive litA litL+
    (-(litU^4/4)-3*litU^2/8-7*litU/4+litC*(litU+litU^2/2)+litU*litV^3/4) +
    litC*(j-litL^2)

private theorem joinedRate_eq : joinedPublishedRate = closedRateNumerator joinedArea / litDen := by
  have hc : Continuous joinedArc := by unfold joinedArc; fun_prop
  have hf : Continuous (fun u => joinedIntegrand (1/2-u) (joinedArc u)) := by
    unfold joinedIntegrand; fun_prop
  have hg : Continuous (fun u => litC*joinedArc u) := continuous_const.mul hc
  have hj : Continuous (fun x => joinedIntegrand (litA+x) (2*x)) := by unfold joinedIntegrand; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u (_ : u ∈ Set.uIcc (0:ℝ) litU) =>
      mixedPrimitive_deriv litK u (by norm_num [litK,litV,litU,litL,litB,litA]))
    ((hf.sub hg).intervalIntegrable _ _)
  change (∫ u in (0:ℝ)..litU, joinedIntegrand (1/2-u) (joinedArc u)-litC*joinedArc u) = _ at he
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at he
  have hroot : Real.sqrt (litK+litU^2) = litV := by
    rw [show litK+litU^2=litV^2 by unfold litK; ring, Real.sqrt_sq (by norm_num [litV,litL,litU,litA,litB])]
  change _ = mixedPrimitive litK litC litU - mixedPrimitive litK litC 0 at he
  unfold mixedPrimitive at he
  rw [hroot] at he
  simp only [zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0), zero_mul,
    zero_div, neg_zero, sub_zero, add_zero, mul_zero] at he
  have hRamp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ Set.uIcc (0:ℝ) litL) => rampPrimitive_deriv litA x)
    (hj.intervalIntegrable _ _)
  unfold joinedPublishedRate closedRateNumerator
  rw [hRamp]
  have hRamp0 : rampPrimitive litA 0 = 0 := by unfold rampPrimitive; ring
  rw [hRamp0, sub_zero]
  congr 1
  unfold joinedArea
  linear_combination he

/-- The literal joined-endpoint reading has a rate strictly between the
reported Conjecture 10.1 benchmark and the smaller rational witness. -/
theorem joinedPublishedRate_bounds :
    (1047360252660355/10^16 : ℝ) < joinedPublishedRate ∧
    joinedPublishedRate < (1047363/10000000 : ℝ) := by
  rw [joinedRate_eq]
  have hD : 0 < litDen := by norm_num [litDen,litL,litA,litB]
  have hc : 0 ≤ litC := by norm_num [litC,litK,litV,litU,litL,litA,litB]
  have mono (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) :
      closedRateNumerator p ≤ closedRateNumerator q := by
    unfold closedRateNumerator
    refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) le_rfl) le_rfl) ?_
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpq 2) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right hpq _) hc
  obtain ⟨lo,hi⟩ := joinedArea_bounds
  constructor
  · apply (lt_div_iff₀ hD).mpr
    exact lt_of_lt_of_le (b := closedRateNumerator (5110315/100000000))
      (by norm_num [closedRateNumerator,rampPrimitive,litDen,litC,litK,litU,litV,litL,litA,litB])
      (mono _ _ (by norm_num) lo.le)
  · apply (div_lt_iff₀ hD).mpr
    exact lt_of_le_of_lt (b := closedRateNumerator (5110324/100000000))
      (mono _ _ (by linarith) hi.le)
      (by norm_num [closedRateNumerator,rampPrimitive,litDen,litC,litK,litU,litV,litL,litA,litB])

end JoinedCurve


section Perturbation
open Filter Set MeasureTheory
open scoped Topology

/-- The half-segment density functional of Theorem 7.2. -/
noncomputable def psIntegrand (t y : ℝ) : ℝ :=
  (3*t-3/4)*y + (3*t/2-9/4)*y^2 - y^3/2

noncomputable def psPhi (F : ℝ → ℝ) : ℝ :=
  3/32 + 3*(∫ t in (0:ℝ)..1/2, F t)^2 +
    ∫ t in (0:ℝ)..1/2, psIntegrand t (F t)

/-- The mixed arc in section 10 of the chapter. -/
noncomputable def psMixedArc (J t : ℝ) : ℝ :=
  t - 3/2 + Real.sqrt ((t-1/2)^2 + 3/2 + 4*J)

private theorem mixedArc_increments {J x y : ℝ}
    (hJ : 0 ≤ J) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
    (y-x)/2 ≤ psMixedArc J y - psMixedArc J x ∧
    psMixedArc J y - psMixedArc J x ≤ y-x := by
  let X := Real.sqrt ((x-1/2)^2 + 3/2 + 4*J)
  let Y := Real.sqrt ((y-1/2)^2 + 3/2 + 4*J)
  have hX : X^2 = (x-1/2)^2 + 3/2 + 4*J :=
    Real.sq_sqrt (by positivity)
  have hY : Y^2 = (y-1/2)^2 + 3/2 + 4*J :=
    Real.sq_sqrt (by positivity)
  have hY1 : 1 ≤ Y := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (y-1/2)]
  have hYX : Y ≤ X := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1-x-y by linarith)]
  have hp : (X-Y)*(X+Y) ≤ y-x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x+y by linarith)]
  change (y-x)/2 ≤ (y-3/2+Y)-(x-3/2+X) ∧
    (y-3/2+Y)-(x-3/2+X) ≤ y-x
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hYX) (show 0 ≤ X+Y-2 by linarith)]
  · linarith

/-- Data identifying the two pure arcs and the mixed branch of the published candidate.
    Only the restriction of the CDF to the half interval enters the functional. -/
structure PSProfile (F : ℝ → ℝ) (a b J : ℝ) : Prop where
  continuous_cdf : Continuous F
  a_nonneg : 0 ≤ a
  pure_length : a < b
  mixed_length : b < 1/2
  area_nonneg : 0 ≤ J
  zero_arc : ∀ t ∈ Icc 0 a, F t = 0
  rising_arc : ∀ t ∈ Icc a b, F t = 2*(t-a)
  mixed_arc : ∀ t ∈ Icc b (1/2), F t = psMixedArc J t
  increments : ∀ x ∈ Icc 0 (1/2), ∀ y ∈ Icc x (1/2),
    0 ≤ F y - F x ∧ F y - F x ≤ 2*(y-x)

/-- A continuous extension to the whole real line of the chapter's half-CDF. -/
noncomputable def psCandidateCDF (a b J t : ℝ) : ℝ :=
  2*(min b (max a t)-a) + psMixedArc J (max b t) - psMixedArc J b

theorem psCandidate_profile {a b J : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1/2)
    (hJ : 0 ≤ J) (hjoin : psMixedArc J b = 2*(b-a)) :
    PSProfile (psCandidateCDF a b J) a b J := by
  refine ⟨?_,ha,hab,hb,hJ,?_,?_,?_,?_⟩
  · unfold psCandidateCDF psMixedArc
    fun_prop
  · intro t ht
    simp [psCandidateCDF, max_eq_left ht.2, min_eq_right hab.le,
      max_eq_left (ht.2.trans hab.le)]
  · intro t ht
    simp [psCandidateCDF, max_eq_right ht.1, min_eq_right ht.2,
      max_eq_left ht.2]
  · intro t ht
    simp [psCandidateCDF, max_eq_right (hab.le.trans ht.1), min_eq_left ht.1,
      max_eq_right ht.1, hjoin]
  · intro x hx y hy
    have h₁ : 0 ≤ max b x := le_max_of_le_left (ha.trans hab.le)
    have h₂ := max_le_max_left b hy.1
    have h₃ : max b y ≤ 1/2 := max_le hb.le hy.2
    have hm := mixedArc_increments hJ h₁ h₂ h₃
    have hClamp := min_le_min_left b (max_le_max_left a hy.1)
    have hid (t : ℝ) : min b (max a t) + max b t = b + max a t := by
      rcases le_total t b with h | h
      · rw [max_eq_left h, min_eq_right (max_le hab.le h), add_comm]
      · rw [max_eq_right h, max_eq_right (hab.le.trans h), min_eq_left h]
    have hLip : max a y - max a x ≤ y-x := by
      rcases le_total a y with h | h
      · rw [max_eq_right h]
        linarith [le_max_right a x]
      · rw [max_eq_left h, max_eq_left (hy.1.trans h)]
        linarith [hy.1]
    unfold psCandidateCDF
    constructor <;> linarith [hm.1, hm.2, hid x, hid y]

/-- Extend the slope-two arc, hold the cap flat and rejoin the mixed arc. -/
noncomputable def psDeform (F : ℝ → ℝ) (b e t : ℝ) : ℝ :=
  max (F t) (F b + 2*min (t-b) e)

private theorem deform_cont {F : ℝ → ℝ} (hF : Continuous F) (b e : ℝ) :
    Continuous (psDeform F b e) := by unfold psDeform; fun_prop

private theorem deform_facts {F : ℝ → ℝ} {a b J e : ℝ}
    (P : PSProfile F a b J) (he : 0 ≤ e) {t : ℝ} (ht : t ∈ Icc 0 (1/2)) :
    (0 ≤ psDeform F b e t - F t ∧ psDeform F b e t - F t ≤ 2*e) ∧
    ((t ≤ b ∨ b+4*e ≤ t) → psDeform F b e t = F t) := by
  have hb0 : 0 ≤ b := P.a_nonneg.trans P.pure_length.le
  have hb := P.mixed_length.le
  by_cases htb : t ≤ b
  · have inc := (P.increments t ht b ⟨htb, hb⟩).2
    have h : psDeform F b e t = F t := by
      unfold psDeform
      rw [max_eq_left]
      linarith [min_le_left (t-b) e]
    rw [h]
    exact ⟨by constructor <;> linarith, fun _ => rfl⟩
  · have hbt : b ≤ t := le_of_not_ge htb
    have hmix := mixedArc_increments P.area_nonneg hb0 hbt ht.2
    rw [← P.mixed_arc b ⟨le_rfl,hb⟩, ← P.mixed_arc t ⟨hbt,ht.2⟩] at hmix
    unfold psDeform
    constructor
    · constructor
      · exact sub_nonneg.mpr (le_max_left _ _)
      · apply sub_le_iff_le_add.mpr
        apply max_le <;> linarith [min_le_right (t-b) e]
    · intro h
      apply max_eq_left
      rcases h with h | h
      · contradiction
      · linarith [min_le_right (t-b) e]

/-- The changed profile is a valid half-CDF, and has the enlarged pure interval. -/
theorem psDeform_admissible {F : ℝ → ℝ} {a b J e : ℝ}
    (P : PSProfile F a b J) (he : 0 ≤ e) (hsmall : b+e ≤ 1/2) :
    (∀ x ∈ Icc (0:ℝ) (1/2), ∀ y ∈ Icc x (1/2),
      0 ≤ psDeform F b e y - psDeform F b e x ∧
      psDeform F b e y - psDeform F b e x ≤ 2*(y-x)) ∧
    (∀ t ∈ Icc 0 a, psDeform F b e t = 0) ∧
    (∀ t ∈ Icc a (b+e), psDeform F b e t = 2*(t-a)) := by
  have hb0 := P.a_nonneg.trans P.pure_length.le
  have hb := P.mixed_length.le
  constructor
  · intro x hx y hy
    have hF := P.increments x hx y hy
    have hxy := hy.1
    unfold psDeform
    constructor
    · apply sub_nonneg.mpr
      exact max_le_max (by linarith) (by linarith [min_le_min_right e (show x-b ≤ y-b by linarith)])
    · apply sub_le_iff_le_add.mpr
      apply max_le
      · linarith [le_max_left (F x) (F b + 2*min (x-b) e)]
      · have hmin : min (y-b) e - min (x-b) e ≤ y-x := by
          rcases le_total (x-b) e with h | h
          · rw [min_eq_left h]
            linarith [min_le_left (y-b) e]
          · rw [min_eq_right h]
            linarith [min_le_right (y-b) e]
        linarith [le_max_right (F x) (F b + 2*min (x-b) e)]
  constructor
  · intro t ht
    exact ((deform_facts P he ⟨ht.1, ht.2.trans (P.pure_length.le.trans hb)⟩).2
      (Or.inl (ht.2.trans P.pure_length.le))).trans (P.zero_arc t ht)
  · intro t ht
    by_cases h : t ≤ b
    · exact ((deform_facts P he ⟨P.a_nonneg.trans ht.1, ht.2.trans hsmall⟩).2
        (Or.inl h)).trans (P.rising_arc t ⟨ht.1,h⟩)
    have hbt : b ≤ t := le_of_not_ge h
    have inc := (P.increments b ⟨hb0,hb⟩ t ⟨hbt,ht.2.trans hsmall⟩).2
    have ft := P.rising_arc b ⟨P.pure_length.le,le_rfl⟩
    unfold psDeform
    rw [min_eq_left (show t-b ≤ e by linarith [ht.2]), max_eq_right (by linarith)]
    linarith

private theorem psIntegrand_lip {t y z : ℝ} (ht : t ∈ Icc 0 (1/2))
    (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    |psIntegrand t y - psIntegrand t z| ≤ 10*|y-z| := by
  let q := (3*t-3/4) + (3*t/2-9/4)*(y+z) - (y^2+y*z+z^2)/2
  have hf : psIntegrand t y - psIntegrand t z = q*(y-z) := by
    dsimp [q, psIntegrand]; ring
  rw [hf, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hyy := mul_le_mul hy.2 hy.2 hy.1 (by norm_num : (0:ℝ) ≤ 1)
  have hzz := mul_le_mul hz.2 hz.2 hz.1 (by norm_num : (0:ℝ) ≤ 1)
  have hyz := mul_le_mul hy.2 hz.2 hz.1 (by norm_num : (0:ℝ) ≤ 1)
  have hm : 0 ≤ y+z := add_nonneg hy.1 hz.1
  dsimp [q]
  apply abs_le.mpr
  constructor <;> nlinarith [ht.1, ht.2, hy.1, hy.2, hz.1, hz.2,
    mul_nonneg ht.1 hm, mul_nonneg (show 0 ≤ 9/4-3*t/2 by linarith [ht.2]) hm,
    mul_nonneg hy.1 hz.1, sq_nonneg y, sq_nonneg z]

/-- Uniform approximation of a half-CDF controls its four-point probability. -/
theorem psPhi_uniform_lipschitz {F G : ℝ → ℝ} {ε : ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hb : ∀ t ∈ Icc 0 (1/2), F t ∈ Icc 0 1 ∧ G t ∈ Icc 0 1)
    (hd : ∀ t ∈ Icc 0 (1/2), |G t-F t| ≤ ε) :
    |psPhi G-psPhi F| ≤ 13*ε/2 := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hd 0 ⟨le_rfl,by norm_num⟩)
  let A := ∫ t in (0:ℝ)..1/2, G t
  let B := ∫ t in (0:ℝ)..1/2, F t
  have bound {h : ℝ → ℝ} {c : ℝ} (hv : ∀ t ∈ Icc (0:ℝ) (1/2), |h t| ≤ c) :
      |∫ t in (0:ℝ)..1/2, h t| ≤ c*(1/2) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=h) (a:=0) (b:=1/2) (C:=c) (by
        intro t ht
        rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at ht
        simpa [Real.norm_eq_abs] using hv t ⟨ht.1.le,ht.2⟩)
    simpa [Real.norm_eq_abs] using hh
  have dU : |A-B| ≤ ε*(1/2) := by
    dsimp [A,B]
    rw [← intervalIntegral.integral_sub (hG.intervalIntegrable ..) (hF.intervalIntegrable ..)]
    exact bound hd
  have hA := bound (h:=G) (c:=1) (fun t ht => by
    have h := (hb t ht).2
    simpa [abs_of_nonneg h.1] using h.2)
  have hB := bound (h:=F) (c:=1) (fun t ht => by
    have h := (hb t ht).1
    simpa [abs_of_nonneg h.1] using h.2)
  change |A| ≤ _ at hA
  change |B| ≤ _ at hB
  have dS : |A^2-B^2| ≤ ε*(1/2) := by
    rw [show A^2-B^2 = (A-B)*(A+B) by ring, abs_mul]
    have hs : |A+B| ≤ 1 := by linarith [abs_add_le A B]
    simpa using mul_le_mul dU hs (abs_nonneg _) (by positivity)
  let f := fun t => psIntegrand t (F t)
  let g := fun t => psIntegrand t (G t)
  have cf : Continuous f := by dsimp [f, psIntegrand]; fun_prop
  have cg : Continuous g := by dsimp [g, psIntegrand]; fun_prop
  have dI : |(∫ t in (0:ℝ)..1/2, g t) - (∫ t in (0:ℝ)..1/2, f t)| ≤ (10*ε)*(1/2) := by
    rw [← intervalIntegral.integral_sub (cg.intervalIntegrable ..) (cf.intervalIntegrable ..)]
    apply bound
    intro t ht
    exact (psIntegrand_lip ht (hb t ht).2 (hb t ht).1).trans
      (mul_le_mul_of_nonneg_left (hd t ht) (by norm_num))
  change |(3/32+3*A^2+(∫ t in (0:ℝ)..1/2, g t)) -
    (3/32+3*B^2+(∫ t in (0:ℝ)..1/2, f t))| ≤ _
  rw [show (3/32+3*A^2+(∫ t in (0:ℝ)..1/2,g t))-
      (3/32+3*B^2+(∫ t in (0:ℝ)..1/2,f t)) =
      3*(A^2-B^2)+((∫ t in (0:ℝ)..1/2,g t)-(∫ t in (0:ℝ)..1/2,f t)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  linarith

private theorem integral_local_change {f g : ℝ → ℝ} {b e C : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hend : b+4*e ≤ 1/2)
    (hoff : ∀ t ∈ Icc 0 (1/2), (t ≤ b ∨ b+4*e ≤ t) → g t = f t)
    (hval : ∀ t ∈ Icc b (b+4*e), |g t-f t| ≤ C) :
    |(∫ t in (0:ℝ)..1/2, g t) - (∫ t in (0:ℝ)..1/2, f t)| ≤ C*(4*e) := by
  rw [← intervalIntegral.integral_sub (hg.intervalIntegrable ..) (hf.intervalIntegrable ..)]
  let h := fun t => g t - f t
  have hc : Continuous h := hg.sub hf
  have split (x y z : ℝ) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable x y (μ := volume)) (hc.intervalIntegrable y z (μ := volume))
  have hbc : b ≤ b+4*e := by linarith
  have zero_on (x y : ℝ) (hxy : x ≤ y)
      (hz : ∀ t ∈ Icc x y, g t = f t) : (∫ t in x..y, h t) = 0 := by
    calc
      _ = ∫ _ in x..y, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hxy]
        intro t ht; simp [h,hz t ht]
      _ = 0 := by simp
  have h1 := zero_on 0 b hb (fun t ht => hoff t ⟨ht.1,ht.2.trans (hbc.trans hend)⟩ (Or.inl ht.2))
  have h2 := zero_on (b+4*e) (1/2) hend
    (fun t ht => hoff t ⟨(hb.trans hbc).trans ht.1,ht.2⟩ (Or.inr ht.1))
  have mid : (∫ t in (0:ℝ)..1/2, h t) = ∫ t in b..(b+4*e), h t := by
    linarith [split 0 b (b+4*e), split 0 (b+4*e) (1/2)]
  change |∫ t in (0:ℝ)..1/2, h t| ≤ _
  rw [mid]
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := h) (a := b) (b := b+4*e) (C := C) (by
      intro t ht
      rw [uIoc_of_le hbc] at ht
      simpa [h, Real.norm_eq_abs] using hval t ⟨ht.1.le,ht.2⟩)
  simpa [Real.norm_eq_abs, abs_of_nonneg he, abs_mul] using bound

/-- The quadratic cost follows from the explicit clamp and the integral formula. -/
theorem psPhi_quadratic {F : ℝ → ℝ} {a b J e : ℝ}
    (P : PSProfile F a b J) (he : 0 ≤ e) (hend : b+4*e ≤ 1/2) :
    |psPhi (psDeform F b e) - psPhi F| ≤ 104*e^2 := by
  let G := psDeform F b e
  have hFc := P.continuous_cdf
  have hGc : Continuous G := deform_cont hFc b e
  have hb := P.a_nonneg.trans P.pure_length.le
  have hb' : b ≤ b+4*e := by linarith
  have hadm := psDeform_admissible P he (by linarith)
  have hF0 := P.zero_arc 0 ⟨le_rfl,P.a_nonneg⟩
  have hG0 := hadm.2.1 0 ⟨le_rfl,P.a_nonneg⟩
  have bbox (t : ℝ) (ht : t ∈ Icc 0 (1/2)) : F t ∈ Icc 0 1 ∧ G t ∈ Icc 0 1 := by
    have hf := P.increments 0 ⟨le_rfl,by norm_num⟩ t ht
    have hg := hadm.1 0 ⟨le_rfl,by norm_num⟩ t ht
    change G 0 = 0 at hG0
    change 0 ≤ G t - G 0 ∧ G t - G 0 ≤ _ at hg
    exact ⟨⟨by linarith [hf.1],by linarith [hf.2,ht.2]⟩,
      ⟨by linarith [hg.1],by linarith [hg.2,ht.2]⟩⟩
  have off := fun t ht => (deform_facts P he (t:=t) ht).2
  have delta (t : ℝ) (ht : t ∈ Icc 0 (1/2)) : |G t-F t| ≤ 2*e := by
    have hh := (deform_facts P he ht).1
    rw [abs_of_nonneg hh.1]
    exact hh.2
  let A := ∫ t in (0:ℝ)..1/2, G t
  let B := ∫ t in (0:ℝ)..1/2, F t
  have dJ : |A-B| ≤ (2*e)*(4*e) :=
    integral_local_change hFc hGc hb he hend off
      (fun t ht => delta t ⟨hb.trans ht.1,ht.2.trans hend⟩)
  have areaBound {H : ℝ → ℝ} (hh : ∀ t ∈ Icc (0:ℝ) (1/2), H t ∈ Icc 0 1) :
      |∫ t in (0:ℝ)..1/2, H t| ≤ 1/2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := H) (a := 0) (b := 1/2) (C := 1) (by
        intro t ht
        rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at ht
        have ht' := hh t ⟨ht.1.le,ht.2⟩
        simpa [Real.norm_eq_abs, abs_of_nonneg ht'.1] using ht'.2)
    norm_num [Real.norm_eq_abs] at h ⊢
    exact h
  have hs : |A+B| ≤ 1 := by
    have hA := areaBound (fun t ht => (bbox t ht).2)
    have hB := areaBound (fun t ht => (bbox t ht).1)
    change |A| ≤ 1/2 at hA
    change |B| ≤ 1/2 at hB
    linarith [abs_add_le A B]
  have dS : |A^2-B^2| ≤ (2*e)*(4*e) := by
    rw [show A^2-B^2 = (A-B)*(A+B) by ring, abs_mul]
    simpa using mul_le_mul dJ hs (abs_nonneg _) (by positivity)
  let f := fun t => psIntegrand t (F t)
  let g := fun t => psIntegrand t (G t)
  have cf : Continuous f := by dsimp [f, psIntegrand]; fun_prop
  have cg : Continuous g := by dsimp [g, psIntegrand]; fun_prop
  have di := integral_local_change cf cg hb he hend (C:=10*(2*e))
    (fun t ht hh => congrArg (psIntegrand t) (off t ht hh)) (by
      intro t ht
      have ht' : t ∈ Icc 0 (1/2) := ⟨hb.trans ht.1,ht.2.trans hend⟩
      exact (psIntegrand_lip ht' (bbox t ht').2 (bbox t ht').1).trans
        (mul_le_mul_of_nonneg_left (delta t ht') (by norm_num)))
  change |(3/32 + 3*A^2 + (∫ t in (0:ℝ)..1/2, g t)) -
    (3/32 + 3*B^2 + (∫ t in (0:ℝ)..1/2, f t))| ≤ _
  rw [show (3/32+3*A^2+(∫ t in (0:ℝ)..1/2,g t))-
      (3/32+3*B^2+(∫ t in (0:ℝ)..1/2,f t)) =
      3*(A^2-B^2)+((∫ t in (0:ℝ)..1/2,g t)-(∫ t in (0:ℝ)..1/2,f t)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  nlinarith only [dS,di]

/-- Fill the original first boxes and the extended second boxes with the original measure. -/
noncomputable def psPerturbedRate (F : ℝ → ℝ) (a b d e : ℝ) : ℝ :=
  psPhi (psDeform F b e) + d*(a^4+(b+e-a)^4)/4

theorem ps_directional_derivative {F : ℝ → ℝ} {a b J d : ℝ}
    (P : PSProfile F a b J) (hd : 0 < d) :
    HasDerivWithinAt (psPerturbedRate F a b d) (d*(b-a)^3) (Ioi 0) 0 ∧
    0 < d*(b-a)^3 := by
  have hDelta0 := psPhi_quadratic P (e:=0) le_rfl (by linarith [P.mixed_length.le])
  have hbase : psPhi (psDeform F b 0) = psPhi F := by
    have : |psPhi (psDeform F b 0)-psPhi F| ≤ 0 := by simpa using hDelta0
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  have hsmall : ∀ᶠ e in 𝓝[>] (0:ℝ), e < (1/2-b)/4 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by linarith [P.mixed_length]))
  have hslope : HasDerivWithinAt (fun e => psPhi (psDeform F b e)) 0 (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' (by simp)).2
    have hId : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hT : Tendsto (fun e : ℝ => 104*e) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:= (104:ℝ))).mul hId
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hT.neg) hT
    all_goals
      filter_upwards [hsmall,self_mem_nhdsWithin] with e he hepos
      change 0 < e at hepos
      rw [slope_def_field, sub_zero, hbase]
      have hq := abs_le.mp (psPhi_quadratic P hepos.le (by linarith))
    · apply (le_div_iff₀ hepos).2
      nlinarith [hq.1]
    · apply (div_le_iff₀ hepos).2
      nlinarith [hq.2]
  have hp : HasDerivAt (fun e : ℝ => d*(a^4+(b+e-a)^4)/4) (d*(b-a)^3) 0 := by
    convert (((((hasDerivAt_const (x:=0) b).add (hasDerivAt_id (0:ℝ))).sub_const a).pow 4
      |>.const_add (a^4) |>.const_mul d).div_const 4) using 1 <;> simp
    ring
  exact ⟨hslope.add hp.hasDerivWithinAt |>.congr_deriv (by ring),
    mul_pos hd (pow_pos (sub_pos.mpr P.pure_length) _)⟩

/-- Every sufficiently small positive deformation improves the recursive candidate. -/
theorem ps_not_local_maximum {F : ℝ → ℝ} {a b J d : ℝ}
    (P : PSProfile F a b J) (hd : 0 < d)
    (hfix : d = psPhi F + d*(a^4+(b-a)^4)/4) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), d < psPerturbedRate F a b d e := by
  have ⟨hder,hpos⟩ := ps_directional_derivative P hd
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hder
  have hh := hs (Ioi_mem_nhds hpos)
  have hbase := psPhi_quadratic P (e:=0) le_rfl (by linarith [P.mixed_length.le])
  have eqPhi : psPhi (psDeform F b 0) = psPhi F := by
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    simpa using hbase
  have hzero : psPerturbedRate F a b d 0 = d := by
    simpa [psPerturbedRate, eqPhi] using hfix.symm
  filter_upwards [hh,self_mem_nhdsWithin] with e hrate he
  change 0 < e at he
  change 0 < slope (psPerturbedRate F a b d) 0 e at hrate
  rw [slope_def_field, sub_zero, hzero] at hrate
  exact sub_pos.mp ((div_pos_iff_of_pos_right he).mp hrate)

theorem psCandidate_not_local_maximum {a b J d : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 1/2)
    (hJ : 0 ≤ J) (hjoin : psMixedArc J b = 2*(b-a)) (hd : 0 < d)
    (hfix : d = psPhi (psCandidateCDF a b J) + d*(a^4+(b-a)^4)/4) :
    HasDerivWithinAt (psPerturbedRate (psCandidateCDF a b J) a b d)
      (d*(b-a)^3) (Ioi 0) 0 ∧
    0 < d*(b-a)^3 ∧
    ∀ᶠ e in 𝓝[>] (0:ℝ), d < psPerturbedRate (psCandidateCDF a b J) a b d e ∧
      ∀ t ∈ Icc 0 (1/2), |psDeform (psCandidateCDF a b J) b e t -
        psCandidateCDF a b J t| ≤ 2*e := by
  have P := psCandidate_profile ha hab hb hJ hjoin
  have D := ps_directional_derivative P hd
  refine ⟨D.1,D.2,?_⟩
  filter_upwards [ps_not_local_maximum P hd hfix, self_mem_nhdsWithin] with e hrate he
  refine ⟨hrate,fun t ht => ?_⟩
  have hh := (deform_facts P (show 0 ≤ e from le_of_lt he) ht).1
  simpa [abs_of_nonneg hh.1] using hh.2

end Perturbation

section ConcreteDeformation
open Filter Set MeasureTheory
open scoped Topology

private noncomputable abbrev joinedCurveParameter : ℝ := (litK-3/2)/4

/-- Half-CDF defined by the two printed endpoints and continuity at the join. -/
noncomputable def joinedCandidateCDF := psCandidateCDF litA litB joinedCurveParameter

private theorem joined_profile : PSProfile joinedCandidateCDF litA litB joinedCurveParameter := by
  have join : psMixedArc joinedCurveParameter litB = 2*(litB-litA) := by
    have hrad : (litB-1/2)^2+3/2+4*joinedCurveParameter = litV^2 := by
      unfold joinedCurveParameter litK litU
      ring
    rw [psMixedArc, hrad, Real.sqrt_sq (by norm_num [litV,litL,litU,litA,litB])]
    unfold litV litL litU
    ring
  exact psCandidate_profile (by norm_num [litA]) (by norm_num [litA,litB])
    (by norm_num [litB]) (by norm_num [joinedCurveParameter,litK,litV,litL,litU,litA,litB]) join

private theorem joinedArc_eq (u : ℝ) :
    psMixedArc joinedCurveParameter (1/2-u) = joinedArc u := by
  unfold psMixedArc joinedArc
  rw [show (1/2-u-1/2)^2+3/2+4*joinedCurveParameter = litK+u^2 by
    unfold joinedCurveParameter; ring]
  ring

/-- Translation of the ramp and reflection of the mixed arc give the split integral. -/
private theorem joinedIntegral_split (H : ℝ → ℝ → ℝ)
    (hc : Continuous (fun t => H t (joinedCandidateCDF t))) (hz : ∀ t, H t 0 = 0) :
    (∫ t in (0:ℝ)..1/2, H t (joinedCandidateCDF t)) =
      (∫ x in (0:ℝ)..litL, H (litA+x) (2*x)) +
      (∫ u in (0:ℝ)..litU, H (1/2-u) (joinedArc u)) := by
  let g := fun t => H t (joinedCandidateCDF t)
  have ab : litA ≤ litB := joined_profile.pure_length.le
  have hL : 0 ≤ litL := sub_nonneg.mpr ab
  have hU : 0 ≤ litU := sub_nonneg.mpr joined_profile.mixed_length.le
  have first : (∫ t in (0:ℝ)..litA, g t) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..litA, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le joined_profile.a_nonneg]
        intro t ht
        simp [g,joined_profile.zero_arc t ht,hz t]
      _ = 0 := by simp
  have ramp : (∫ t in litA..litB, g t) = ∫ x in (0:ℝ)..litL, H (litA+x) (2*x) := by
    have htr := intervalIntegral.integral_comp_add_left (a:=(0:ℝ)) (b:=litL) g litA
    rw [add_zero, show litA+litL=litB by unfold litL; ring] at htr
    rw [← htr]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hL]
    intro x hx
    have hr := joined_profile.rising_arc (litA+x)
      ⟨by linarith [hx.1], by dsimp [litL] at hx; linarith [hx.2]⟩
    dsimp [g]
    rw [hr, add_sub_cancel_left]
  have mixed : (∫ t in litB..1/2, g t) =
      ∫ u in (0:ℝ)..litU, H (1/2-u) (joinedArc u) := by
    have htr := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=litU) g (1/2)
    rw [sub_zero, show 1/2-litU=litB by unfold litU; ring] at htr
    rw [← htr]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hU]
    intro u hu
    have hr := joined_profile.mixed_arc (1/2-u)
      ⟨by dsimp [litU] at hu; linarith [hu.2], by linarith [hu.1]⟩
    dsimp [g]
    rw [hr,joinedArc_eq]
  have hga := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 litA (μ:=volume)) (hc.intervalIntegrable litA litB)
  have hgb := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 litB (μ:=volume)) (hc.intervalIntegrable litB (1/2))
  change (∫ t in (0:ℝ)..litA,g t)+(∫ t in litA..litB,g t)=(∫ t in (0:ℝ)..litB,g t) at hga
  change (∫ t in (0:ℝ)..litB,g t)+(∫ t in litB..1/2,g t)=(∫ t in (0:ℝ)..1/2,g t) at hgb
  change (∫ t in (0:ℝ)..1/2,g t) = _
  rw [← hgb,← hga,first,ramp,mixed,zero_add]

theorem joinedPublishedRate_fixed_point :
    joinedPublishedRate = psPhi joinedCandidateCDF +
      joinedPublishedRate*(litA^4+(litB-litA)^4)/4 := by
  have harea := joinedIntegral_split (fun _ y => y) joined_profile.continuous_cdf (fun _ => rfl)
  have hder (x : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hRamp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ Set.uIcc (0:ℝ) litL) => hder x)
    ((show Continuous (fun x : ℝ => 2*x) by fun_prop).intervalIntegrable 0 litL (μ:=volume))
  have hA : (∫ t in (0:ℝ)..1/2, joinedCandidateCDF t) = joinedArea := by
    change _ = (∫ x in (0:ℝ)..litL, 2*x)+(∫ u in (0:ℝ)..litU, joinedArc u) at harea
    rw [hRamp] at harea
    simpa [joinedArea] using harea
  have hc := joined_profile.continuous_cdf
  have hI := joinedIntegral_split psIntegrand (by unfold psIntegrand; fun_prop)
    (by intro t; simp [psIntegrand])
  let N : ℝ := 3/32+3*joinedArea^2+
    (∫ x in (0:ℝ)..litL, joinedIntegrand (litA+x) (2*x))+
    (∫ u in (0:ℝ)..litU, joinedIntegrand (1/2-u) (joinedArc u))
  have hn : psPhi joinedCandidateCDF = N := by
    unfold psPhi
    rw [hA,hI]
    unfold N
    rw [show psIntegrand = joinedIntegrand from rfl]
    ring
  rw [hn]
  change N/litDen = N+(N/litDen)*(litA^4+(litB-litA)^4)/4
  have hD : litDen ≠ 0 := by norm_num [litDen,litL,litA,litB]
  let q := N/litDen
  have hq : q*(1-(litA^4+(litB-litA)^4)/4) = N := div_mul_cancel₀ N hD
  change q = N+q*(litA^4+(litB-litA)^4)/4
  linear_combination hq

/-- Positive right derivative and strict nearby improvements for the joined-endpoint curve. -/
theorem joinedPublishedRate_not_local_maximum :
    HasDerivWithinAt (psPerturbedRate joinedCandidateCDF litA litB joinedPublishedRate)
      (joinedPublishedRate*(litB-litA)^3) (Ioi 0) 0 ∧
    0 < joinedPublishedRate*(litB-litA)^3 ∧
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      joinedPublishedRate < psPerturbedRate joinedCandidateCDF litA litB joinedPublishedRate e := by
  have hd : 0 < joinedPublishedRate := lt_trans (by norm_num) joinedPublishedRate_bounds.1
  have D := ps_directional_derivative joined_profile hd
  exact ⟨D.1,D.2,ps_not_local_maximum joined_profile hd joinedPublishedRate_fixed_point⟩

end ConcreteDeformation


/-! ## A finite permutation encoded by two ordered binary words

The two groups have the same binary word. Selecting points of a group
amounts to selecting strictly increasing indices in its word. A bit is
retained once for each index selection by `sublistsLen`, so equal words
coming from different selections are counted with their multiplicities. -/
namespace FiniteWitness
open FourSegment

def halfWord : List Bool :=
  ("111111111111111111111111111111111111111111000110101101010110101101" ++
   "01101011010110101011010101010110101010101010101101010101010101").toList.map (· == '1')

def word : List Bool := halfWord ++ halfWord.reverse.map (!·)

def selections (bits pattern : List Bool) : Nat :=
  (bits.sublistsLen pattern.length).count pattern

private theorem count_prefixed (bit c : Bool) (w : List Bool) (L : List (List Bool)) :
    (L.map (bit :: ·)).count (c::w) = if bit = c then L.count w else 0 := by
  induction L with
  | nil => simp
  | cons p t ih =>
    by_cases hb : bit = c <;> by_cases hw : p = w <;>
      simp_all

@[simp] private theorem selections_empty (x : List Bool) : selections x [] = 1 := by
  simp [selections]

@[simp] private theorem empty_selections (c : Bool) (w : List Bool) :
    selections [] (c::w) = 0 := by simp [selections]

private theorem selections_cons (b c : Bool) (xs w : List Bool) :
    selections (b::xs) (c::w) =
      selections xs (c::w) + if b = c then selections xs w else 0 := by
  simp [selections, List.sublistsLen_succ_cons, count_prefixed]

def prependBit (b : Bool) (h : Counts) : Counts :=
  { c0 := h.c0 + if b then 0 else 1
    c1 := h.c1 + if b then 1 else 0
    c01 := h.c01 + if b then 0 else h.c1
    c10 := h.c10 + if b then h.c0 else 0
    c010 := h.c010 + if b then 0 else h.c10
    c101 := h.c101 + if b then h.c01 else 0
    c0101 := h.c0101 + if b then 0 else h.c101 }

def counts (xs : List Bool) := xs.foldr prependBit {}

private theorem selections_represented (xs : List Bool) :
    represents (selections xs) (counts xs) := by
  induction xs with
  | nil => simp [represents, counts]
  | cons b xs ih =>
    change represents (selections (b::xs)) (prependBit b (counts xs))
    rcases ih with ⟨he,h0,h1,h01,h10,h010,h101,h0101⟩
    cases b <;> simp [represents, prependBit, selections_cons,
      he,h0,h1,h01,h10,h010,h101,h0101]

def hitSelections (xs : List Bool) : Nat :=
  (successfulPairs.map fun (w,z) => selections xs w * selections xs z).sum

private theorem hitSelections_count (xs : List Bool) :
    hitSelections xs =
    let h := counts xs
    2*h.c0101 + (h.c0+h.c1)*(h.c101+h.c010) + h.c10^2 := by
  rcases selections_represented xs with ⟨he,h0,h1,h01,h10,h010,h101,h0101⟩
  simp [hitSelections, seven_color_pairs, he,h0,h1,h10,h010,h101,h0101]
  ring

def site (h i : Nat) (group color : Bool) : Nat × Nat :=
  if group then ((if color then 0 else 4*h)+i,2*h+i)
  else (2*h+i,(if color then 5*h else h)-i)

/-- The selected planar points in increasing x-order. Left-band points
come first, followed by the middle-x group and finally the right band. -/
def orderedSelection (h : Nat) (x y : List (Bool × Nat)) : List (Nat × Nat) :=
  let left := (y.filter Prod.fst).map fun p => site h p.2 true true
  let mid := x.map fun p => site h p.2 false p.1
  let right := (y.filter (fun p => !p.1)).map fun p => site h p.2 true false
  left ++ mid ++ right

def geometricSuccess (h : Nat) (x y : List (Bool × Nat)) : Bool :=
  match (orderedSelection h x y).map Prod.snd with
  | [a,b,c,d] => decide (c < a ∧ a < d ∧ d < b)
  | _ => false

private theorem shifted_order (l : List (Bool × Nat)) (n : Nat)
    (h : (l.map Prod.snd).Pairwise (· < ·)) :
    (l.map (fun p => n+p.2)).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  exact (List.pairwise_map.mp h).imp (fun h => Nat.add_lt_add_left h _)

theorem orderedSelection_x_order (h : Nat) (x y : List (Bool × Nat))
    (hx : (x.map Prod.snd).Pairwise (· < ·)) (hy : (y.map Prod.snd).Pairwise (· < ·))
    (bx : ∀ p ∈ x, p.2 < h) (byr : ∀ p ∈ y, p.2 < h) :
    ((orderedSelection h x y).map Prod.fst).Pairwise (· < ·) := by
  have sorted_y := List.pairwise_map.mp hy
  have hy0 := sorted_y.filter (fun p : Bool × Nat => !p.1)
  have hy1 := sorted_y.filter Prod.fst
  have left_order : ((y.filter Prod.fst).map Prod.snd).Pairwise (· < ·) :=
    List.pairwise_map.mpr hy1
  have mid_order := shifted_order x (2*h) hx
  have right_order := shifted_order _ (4*h) (List.pairwise_map.mpr hy0)
  simp only [orderedSelection, List.map_append, List.map_map, Function.comp_def, site,
    Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.pairwise_append,
    List.mem_append, List.mem_map, List.mem_filter] at *
  refine ⟨⟨left_order,mid_order,?_⟩,right_order,?_⟩
  · rintro a ⟨p,⟨hp,hc⟩,rfl⟩ b ⟨v,hv,rfl⟩
    have := byr p hp
    omega
  · rintro a (⟨p,⟨hp,hc⟩,rfl⟩|⟨p,hp,rfl⟩) b ⟨v,⟨hv,hc'⟩,rfl⟩
    · have := byr p hp
      omega
    · have := bx p hp
      omega

private theorem geometry0 (h i0 i1 i2 i3 : Nat) (b0 b1 b2 b3 : Bool)
    (ho0 : i0 < i1) (ho1 : i1 < i2) (ho2 : i2 < i3) (_he3 : i3 < h) :
    geometricSuccess h [] [(b0,i0),(b1,i1),(b2,i2),(b3,i3)] = success [] [b0,b1,b2,b3] := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  all_goals first
    | change decide (_ ∧ _ ∧ _) = true
    | change decide (_ ∧ _ ∧ _) = false
  all_goals simp [site]
  all_goals omega

private theorem geometry1 (h i0 i1 i2 i3 : Nat) (b0 b1 b2 b3 : Bool)
    (he0 : i0 < h) (ho1 : i1 < i2) (ho2 : i2 < i3) (he3 : i3 < h) :
    geometricSuccess h [(b0,i0)] [(b1,i1),(b2,i2),(b3,i3)] = success [b0] [b1,b2,b3] := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  all_goals first
    | change decide (_ ∧ _ ∧ _) = true
    | change decide (_ ∧ _ ∧ _) = false
  all_goals simp [site]
  all_goals omega

private theorem geometry2 (h i0 i1 i2 i3 : Nat) (b0 b1 b2 b3 : Bool)
    (ho0 : i0 < i1) (he1 : i1 < h) (ho2 : i2 < i3) (he3 : i3 < h) :
    geometricSuccess h [(b0,i0),(b1,i1)] [(b2,i2),(b3,i3)] = success [b0,b1] [b2,b3] := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  all_goals first
    | change decide (_ ∧ _ ∧ _) = true
    | change decide (_ ∧ _ ∧ _) = false
  all_goals simp [site]
  all_goals omega

private theorem geometry3 (h i0 i1 i2 i3 : Nat) (b0 b1 b2 b3 : Bool)
    (ho0 : i0 < i1) (ho1 : i1 < i2) (he2 : i2 < h) (he3 : i3 < h) :
    geometricSuccess h [(b0,i0),(b1,i1),(b2,i2)] [(b3,i3)] = success [b0,b1,b2] [b3] := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  all_goals first
    | change decide (_ ∧ _ ∧ _) = true
    | change decide (_ ∧ _ ∧ _) = false
  all_goals simp [site]
  all_goals omega

private theorem geometry4 (h i0 i1 i2 i3 : Nat) (b0 b1 b2 b3 : Bool)
    (ho0 : i0 < i1) (ho1 : i1 < i2) (ho2 : i2 < i3) (he3 : i3 < h) :
    geometricSuccess h [(b0,i0),(b1,i1),(b2,i2),(b3,i3)] [] = success [b0,b1,b2,b3] [] := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  all_goals first
    | change decide (_ ∧ _ ∧ _) = true
    | change decide (_ ∧ _ ∧ _) = false
  all_goals simp [site]
  all_goals omega

private theorem cases_four {α : Type*} (l : List α) (hl : l.length ≤ 4) :
    l = [] ∨ (∃ a, l = [a]) ∨ (∃ a b, l = [a,b]) ∨
      (∃ a b c, l = [a,b,c]) ∨ (∃ a b c d, l = [a,b,c,d]) := by
  rcases l with _ | ⟨a,l⟩
  · exact Or.inl rfl
  rcases l with _ | ⟨b,l⟩
  · exact Or.inr (Or.inl ⟨_,rfl⟩)
  rcases l with _ | ⟨c,l⟩
  · exact Or.inr (Or.inr (Or.inl ⟨_,_,rfl⟩))
  rcases l with _ | ⟨d,l⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,_,_,rfl⟩)))
  rcases l with _ | ⟨e,l⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,_,_,_,rfl⟩)))
  simp at hl
  omega

def indexOrdered (h : Nat) (ls : List (Bool × Nat)) : Prop :=
  (ls.map Prod.snd).Pairwise (· < ·) ∧ ∀ p ∈ ls, p.2 < h

/-- For every possible selection of four distinct indices, the color-word
test computes the pattern of the actual planar coordinates. -/
theorem geometricSuccess_eq_word_test (h : Nat) (xs ys : List (Bool × Nat))
    (hx : indexOrdered h xs) (hy : indexOrdered h ys) (hl : xs.length+ys.length=4) :
    geometricSuccess h xs ys = success (xs.map Prod.fst) (ys.map Prod.fst) := by
  have lx := cases_four xs (by omega)
  have ly := cases_four ys (by omega)
  rcases lx with rfl | ⟨⟨bx0,ix0⟩,rfl⟩ | ⟨⟨bx0,ix0⟩,⟨bx1,ix1⟩,rfl⟩ | ⟨⟨bx0,ix0⟩,⟨bx1,ix1⟩,⟨bx2,ix2⟩,rfl⟩ | ⟨⟨bx0,ix0⟩,⟨bx1,ix1⟩,⟨bx2,ix2⟩,⟨bx3,ix3⟩,rfl⟩ <;>
    rcases ly with rfl | ⟨⟨by0,iy0⟩,rfl⟩ | ⟨⟨by0,iy0⟩,⟨by1,iy1⟩,rfl⟩ | ⟨⟨by0,iy0⟩,⟨by1,iy1⟩,⟨by2,iy2⟩,rfl⟩ | ⟨⟨by0,iy0⟩,⟨by1,iy1⟩,⟨by2,iy2⟩,⟨by3,iy3⟩,rfl⟩
  all_goals simp only [List.length_cons, List.length_nil] at hl
  all_goals try omega
  all_goals simp [indexOrdered] at hx hy
  all_goals first
    | apply geometry0 <;> omega
    | apply geometry1 <;> omega
    | apply geometry2 <;> omega
    | apply geometry3 <;> omega
    | apply geometry4 <;> omega

private theorem indexOrdered_selection (bits : List Bool) {ls : List (Bool × Nat)}
    {k : Nat} (h : ls ∈ bits.zipIdx.sublistsLen k) : indexOrdered bits.length ls := by
  have sub := (List.mem_sublistsLen.mp h).1
  refine ⟨List.Pairwise.sublist (sub.map Prod.snd) ?_, ?_⟩
  · rw [List.zipIdx_map_snd]
    exact List.pairwise_lt_range' 1
  · intro p hp
    simpa using List.snd_lt_of_mem_zipIdx (sub.subset hp)

theorem finite_selection_geometry (bits : List Bool) {xs ys : List (Bool × Nat)}
    {i j : Nat} (sum_four : i+j=4)
    (hx : xs ∈ bits.zipIdx.sublistsLen i) (hy : ys ∈ bits.zipIdx.sublistsLen j) :
    geometricSuccess bits.length xs ys = success (xs.map Prod.fst) (ys.map Prod.fst) :=
  geometricSuccess_eq_word_test _ _ _ (indexOrdered_selection bits hx)
    (indexOrdered_selection bits hy) (by
      rw [List.length_of_sublistsLen hx, List.length_of_sublistsLen hy]
      exact sum_four)

private theorem words_complete (w : List Bool) (n : Nat) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words, List.mem_map]
    | cons b w => cases b <;> simp [words, List.mem_map, ih]

private theorem success_iff_listed (w z : List Bool) (hl : w.length+z.length=4) :
    (w,z) ∈ successfulPairs ↔ success w z = true := by
  simp only [successfulPairs, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k,hk,hs,h⟩
    exact h
  · intro hs
    exact ⟨w.length, by omega, ⟨w, (words_complete _ _).mpr rfl,
      z, (words_complete _ _).mpr (by omega), rfl⟩, hs⟩

theorem geometric_hit_iff_listed (bits : List Bool) {xs ys : List (Bool × Nat)}
    {i j : Nat} (hf : i+j=4)
    (hx : xs ∈ bits.zipIdx.sublistsLen i) (hy : ys ∈ bits.zipIdx.sublistsLen j) :
    geometricSuccess bits.length xs ys = true ↔
      (xs.map Prod.fst,ys.map Prod.fst) ∈ successfulPairs := by
  rw [finite_selection_geometry bits hf hx hy]
  exact (success_iff_listed _ _ (by simp [List.length_of_sublistsLen hx,
    List.length_of_sublistsLen hy, hf])).symm

private theorem sublistsLen_map {α β : Type*} (f : α → β) (xs : List α) (k : Nat) :
    (xs.sublistsLen k).map (List.map f) = (xs.map f).sublistsLen k := by
  induction xs generalizing k with
  | nil => cases k <;> simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ n =>
      simp [List.sublistsLen_succ_cons, ← ih, List.map_map, Function.comp_def]

/-- Counts index subsets with a given color word, retaining the indices in the
enumeration up to the final projection. -/
def indexMultiplicity (bits pat : List Bool) : Nat :=
  ((bits.zipIdx.sublistsLen pat.length).map (List.map Prod.fst)).count pat

theorem indexMultiplicity_eq (bits pat : List Bool) :
    indexMultiplicity bits pat = selections bits pat := by
  rw [indexMultiplicity, sublistsLen_map, List.zipIdx_map_fst]
  rfl

def geometricHits (bits : List Bool) : Nat :=
  (successfulPairs.map fun (w,z) => indexMultiplicity bits w * indexMultiplicity bits z).sum

theorem geometricHits_eq (bits : List Bool) : geometricHits bits = hitSelections bits := by
  simp only [geometricHits, hitSelections, indexMultiplicity_eq]

/-- The unranked planar coordinates of the two points at index i. -/
def points (bits : List Bool) : List (Nat × Nat) :=
  let h := bits.length
  bits.zipIdx.flatMap fun (b,i) =>
    [site h i false b, site h i true b]

private def axis (vertical : Bool) (p : Nat × Nat) : Nat :=
  if vertical then p.2 else p.1

/-- Both sites at every index are distinct on each axis, and no site at
a later index repeats an earlier coordinate. -/
private theorem axes_nodup (bits : List Bool) (vertical : Bool) :
    ((points bits).map (axis vertical)).Nodup := by
  have ordered : bits.zipIdx.Pairwise (fun u v => u.2 < v.2) := by
    have hs : (bits.zipIdx.map Prod.snd).Pairwise (· < ·) := by
      rw [List.zipIdx_map_snd]
      exact List.pairwise_lt_range' 1
    exact List.pairwise_map.mp hs
  unfold points
  rw [List.map_flatMap]
  apply List.pairwise_flatMap.mpr
  constructor
  · rintro ⟨c,i⟩ hi
    have h : i < bits.length := by simpa using List.snd_lt_of_mem_zipIdx hi
    change [axis vertical (site bits.length i false c),
      axis vertical (site bits.length i true c)].Pairwise (· ≠ ·)
    apply List.pairwise_pair.mpr
    cases vertical <;> cases c <;>
      simp only [axis, site, Bool.false_eq_true, ↓reduceIte] <;> omega
  · apply ordered.imp_of_mem
    rintro ⟨c,i⟩ ⟨d,j⟩ hi hj hij x hx y hy
    have h : i < bits.length := by simpa using List.snd_lt_of_mem_zipIdx hi
    have h' : j < bits.length := by simpa using List.snd_lt_of_mem_zipIdx hj
    change i < j at hij
    cases vertical <;> cases c <;> cases d <;>
      simp [axis, site] at hx hy <;> omega

set_option maxRecDepth 16384 in
theorem finite_axes_injective :
    ((points word).map Prod.fst).Nodup ∧ ((points word).map Prod.snd).Nodup ∧
    (points word).length = 512 := by
  exact ⟨axes_nodup word false, axes_nodup word true, by decide +kernel⟩

def witnessPoint (i : Fin 512) : Nat × Nat :=
  (points word)[i.val]'(by rw [finite_axes_injective.2.2]; exact i.isLt)

private theorem axis_injective (f : Nat × Nat → Nat) (hf : ((points word).map f).Nodup) :
    Function.Injective (fun i => f (witnessPoint i)) := by
  intro i j h
  apply Fin.ext
  apply hf.eq_of_getElem_eq (i := i.val) (j := j.val)
    (by simp [finite_axes_injective.2.2])
    (by simp [finite_axes_injective.2.2])
  simpa [witnessPoint] using h

noncomputable def xRank : Equiv.Perm (Fin 512) :=
  rankBy (Fintype.card_fin 512) (fun i => (witnessPoint i).1)
    (axis_injective Prod.fst finite_axes_injective.1)

noncomputable def yRank : Equiv.Perm (Fin 512) :=
  rankBy (Fintype.card_fin 512) (fun i => (witnessPoint i).2)
    (axis_injective Prod.snd finite_axes_injective.2.1)

noncomputable def permutation512 : Equiv.Perm (Fin 512) := xRank.symm.trans yRank

theorem permutation512_occurs (a b c d : Fin 512) :
    Occurs2413 permutation512 (xRank a) (xRank b) (xRank c) (xRank d) ↔
      (witnessPoint a).1 < (witnessPoint b).1 ∧ (witnessPoint b).1 < (witnessPoint c).1 ∧
      (witnessPoint c).1 < (witnessPoint d).1 ∧ (witnessPoint c).2 < (witnessPoint a).2 ∧
      (witnessPoint a).2 < (witnessPoint d).2 ∧ (witnessPoint d).2 < (witnessPoint b).2 := by
  simp only [Occurs2413, permutation512, Equiv.trans_apply, Equiv.symm_apply_apply,
    xRank, yRank, rankBy_lt]

set_option maxRecDepth 16384 in
theorem finite_selection_count : hitSelections word = 299841229 := by
  rw [hitSelections_count]
  decide +kernel

theorem ordinary_permutation_count : geometricHits word = 299841229 :=
  (geometricHits_eq word).trans finite_selection_count

def runs : List Bool → List (Bool × Nat)
  | [] => []
  | b::xs =>
    match runs xs with
    | [] => [(b,1)]
    | (c,k)::rest => if b = c then (b,k+1)::rest else (b,1)::(c,k)::rest

private theorem runs_cover (bits : List Bool) :
    (runs bits).flatMap (fun p => List.replicate p.2 p.1) = bits := by
  induction bits with
  | nil => rfl
  | cons b xs ih =>
    cases hr : runs xs with
    | nil =>
      have hx : xs = [] := by simpa [hr] using ih.symm
      subst xs
      rfl
    | cons p tail =>
      obtain ⟨c,k⟩ := p
      have hx : List.replicate k c ++ tail.flatMap (fun p => List.replicate p.2 p.1) = xs := by
        simpa [hr] using ih
      by_cases hb : b = c
      · subst c
        simpa [runs, hr, List.replicate_succ] using congrArg (b :: ·) hx
      · simpa [runs, hr, hb, List.replicate_succ] using congrArg (b :: ·) hx

def between (a t b : Nat) : Prop := min a b ≤ t ∧ t ≤ max a b

/-- A monochromatic run is simultaneously an interval in both coordinate
orders. The claim applies to arbitrary words and both groups. -/
theorem run_projections {h a b i : Nat} (hab : a ≤ b) (hb : b < h) (hi : i < h)
    (g c group color : Bool) (pure : a ≤ i → i ≤ b → color = c) :
    (between (site h a g c).1 (site h i group color).1 (site h b g c).1 ↔
      group = g ∧ a ≤ i ∧ i ≤ b) ∧
    (between (site h a g c).2 (site h i group color).2 (site h b g c).2 ↔
      group = g ∧ a ≤ i ∧ i ≤ b) := by
  cases g <;> cases c <;> cases group <;> cases color <;>
    simp [between,site] at * <;> omega

theorem run_monotone {h i j : Nat} (hij : i < j) (hj : j < h) (g c : Bool) :
    (site h i g c).1 < (site h j g c).1 ∧
    (if g then (site h i g c).2 < (site h j g c).2
     else (site h j g c).2 < (site h i g c).2) := by
  cases g <;> cases c <;> simp [site] <;> omega

def blockFourth (xs : List Bool) : Nat :=
  2 * ((runs xs).map (fun p => p.2^4)).sum

set_option maxRecDepth 16384 in
theorem finite_run_sizes :
    2*(runs word).length = 300 ∧ blockFourth word = 12448000 ∧ word.length = 256 := by decide +kernel

/-- The cross-block probability divided by the geometric exit factor. -/
def liftRate (xs : List Bool) : ℚ :=
  (24 * hitSelections xs : Nat) / (↑((2*xs.length)^4-blockFourth xs : Nat) : ℚ)

theorem finite_lift_rate : liftRate word = 299841229 / 2862792864 := by
  rw [liftRate, finite_selection_count, finite_run_sizes.2.1, finite_run_sizes.2.2]
  norm_num

theorem finite_lift_series :
    HasSum (fun k : Nat => (24 * (hitSelections word : ℝ) / (2 * (word.length : ℝ))^4) *
      ((blockFourth word : ℝ) / (2 * (word.length : ℝ))^4)^k)
      (299841229 / 2862792864) := by
  rw [finite_selection_count, finite_run_sizes.2.1, finite_run_sizes.2.2]
  have h := (hasSum_geometric_of_lt_one (r := (12448000 : ℝ)/512^4)
    (by norm_num) (by norm_num)).mul_left (24*(299841229:ℝ)/512^4)
  convert h using 1 <;> norm_num

end FiniteWitness


namespace FourSegment

/-- Physical coordinates multiplied by four. False group means middle x;
false color selects the bottom or right arm. -/
def physicalSite (u : ℝ) (group color : Bool) : ℝ × ℝ :=
  if group then ((if color then 0 else 3)+u, 1+2*u)
  else (1+2*u,(if color then 4 else 1)-u)

private theorem physical_site_comparisons {u v : ℝ} {h i j : Nat}
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hi : i < h) (hj : j < h) (ltuv : u < v ↔ i < j) (ltvu : v < u ↔ j < i)
    (g c g' c' : Bool) :
    ((physicalSite u g c).1 < (physicalSite v g' c').1 ↔
      (FiniteWitness.site h i g c).1 < (FiniteWitness.site h j g' c').1) ∧
    ((physicalSite u g c).2 < (physicalSite v g' c').2 ↔
      (FiniteWitness.site h i g c).2 < (FiniteWitness.site h j g' c').2) := by
  have ord : (u < v ∧ i < j) ∨ (u = v ∧ i = j) ∨ (v < u ∧ j < i) := by
    rcases lt_trichotomy u v with z|z|z
    · exact Or.inl ⟨z,ltuv.mp z⟩
    · have n : ¬ i < j := fun k => (ne_of_lt (ltuv.mpr k)) z
      have m : ¬ j < i := fun k => (ne_of_lt (ltvu.mpr k)) z.symm
      exact Or.inr (Or.inl ⟨z,by omega⟩)
    · exact Or.inr (Or.inr ⟨z,ltvu.mp z⟩)
  rcases ord with ⟨ru,ri⟩ | ⟨ru,ri⟩ | ⟨ru,ri⟩ <;>
    cases g <;> cases c <;> cases g' <;> cases c'
  all_goals
    simp only [physicalSite, FiniteWitness.site, Bool.false_eq_true, ↓reduceIte]
    constructor <;> constructor <;> intro he <;>
      first | omega | linarith

/-- Ranking the sampled central coordinates simultaneously preserves both
physical coordinate orders, so all four-point tests transfer to the
finite color-word model. The open interval omits the two segment endpoints. -/
theorem physical_sample_ranking (s : Finset ℝ) (inside : ∀ t ∈ s, 0 < t ∧ t < 1) :
    ∃ (h : Nat) (r : ℝ → Nat), (∀ t ∈ s, r t < h) ∧
      (∀ u ∈ s, ∀ v ∈ s, u < v ↔ r u < r v) ∧
      ∀ u ∈ s, ∀ v ∈ s, ∀ g c g' c' : Bool,
        ((physicalSite u g c).1 < (physicalSite v g' c').1 ↔
          (FiniteWitness.site h (r u) g c).1 < (FiniteWitness.site h (r v) g' c').1) ∧
        ((physicalSite u g c).2 < (physicalSite v g' c').2 ↔
          (FiniteWitness.site h (r u) g c).2 < (FiniteWitness.site h (r v) g' c').2) := by
  classical
  let e := (s.orderIsoOfFin rfl).symm
  let r := fun t => if ht : t ∈ s then (e ⟨t,ht⟩).val else 0
  have bound : ∀ t ∈ s, r t < s.card := by
    intro t ht
    simpa only [r, dite_eq_left ht] using (e ⟨t,ht⟩).isLt
  have rel : ∀ u ∈ s, ∀ v ∈ s, u < v ↔ r u < r v := by
    intro u hu v hv
    simp only [r, dite_eq_left hu, dite_eq_left hv]
    exact (e.lt_iff_lt (x := ⟨u,hu⟩) (y := ⟨v,hv⟩)).symm
  refine ⟨_,r,bound,rel,?_⟩
  intro u hu v hv g c g' c'
  exact physical_site_comparisons (inside _ hu).1 (inside _ hu).2
    (inside _ hv).1 (inside _ hv).2 (bound _ hu) (bound _ hv)
    (rel _ hu _ hv) (rel _ hv _ hu) g c g' c'

end FourSegment


namespace RunTemplate

private def prefixScore : Nat → List (Nat × Nat) → Nat
  | 0, _ => 0
  | _+1, [] => 0
  | k+1, a :: xs => a.2 * tripleCount a.1 xs + prefixScore k xs

private theorem score_split (k : Nat) (xs : List (Nat × Nat)) :
    runScore xs = prefixScore k xs + runScore (xs.drop k) := by
  induction k generalizing xs with
  | zero => simp [prefixScore]
  | succ k ih =>
    cases xs with
    | nil => simp [runScore,prefixScore]
    | cons a xs =>
      change a.2 * tripleCount a.1 xs + runScore xs =
        a.2 * tripleCount a.1 xs + prefixScore k xs + runScore (xs.drop k)
      rw [ih xs, Nat.add_assoc]

/-- The same first-row contributions, evaluated by height range sums. -/
private def treePrefix : Nat → List (Nat × Nat) → Nat
  | 0, _ => 0
  | _+1, [] => 0
  | k+1, a :: xs => a.2 * rangeTriple a.1 xs + treePrefix k xs

private theorem treePrefix_eq (k : Nat) (xs : List (Nat × Nat))
    (bounded : ∀ p ∈ xs, p.1 < 2^9) : treePrefix k xs = prefixScore k xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons p ps =>
      have hb : ∀ a ∈ ps, a.1 < 2^9 := fun a ha => bounded a (List.mem_cons_of_mem _ ha)
      simp only [treePrefix,prefixScore,rangeTriple_eq _ _ hb,ih ps hb]

private theorem score_step {i k v rest : Nat}
    (h : treePrefix k (rows.drop i) = v)
    (tail : runScore (rows.drop (i+k)) = rest) :
    runScore (rows.drop i) = v + rest := by
  have key : rows.all (fun p => decide (p.1 < 2^9)) = true := by decide +kernel
  have hb : ∀ p ∈ rows.drop i, p.1 < 2^9 := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp key a ((List.drop_sublist i rows).subset ha))
  have left := (treePrefix_eq k (rows.drop i) hb).symm.trans h
  have right : runScore ((rows.drop i).drop k) = rest := by
    simpa only [List.drop_drop] using tail
  exact (score_split k (rows.drop i)).trans (congrArg₂ Nat.add left right)

section

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

/- The certified subtotals partition the horizontal ranks. Smaller groups at
the left keep the amount of kernel work per certificate bounded. -/
private theorem subtotal0 : treePrefix 1 (rows.drop 0) = 98415870 := by decide_cbv
private theorem subtotal1 : treePrefix 1 (rows.drop 1) = 4656902 := by decide_cbv
private theorem subtotal2 : treePrefix 1 (rows.drop 2) = 2322931 := by decide_cbv
private theorem subtotal3 : treePrefix 1 (rows.drop 3) = 4634240 := by decide_cbv
private theorem subtotal4 : treePrefix 1 (rows.drop 4) = 2311155 := by decide_cbv
private theorem subtotal5 : treePrefix 1 (rows.drop 5) = 2304907 := by decide_cbv
private theorem subtotal6 : treePrefix 1 (rows.drop 6) = 4596758 := by decide_cbv
private theorem subtotal7 : treePrefix 1 (rows.drop 7) = 2291711 := by decide_cbv
private theorem subtotal8 : treePrefix 1 (rows.drop 8) = 4569542 := by decide_cbv
private theorem subtotal9 : treePrefix 1 (rows.drop 9) = 2277701 := by decide_cbv
private theorem subtotal10 : treePrefix 1 (rows.drop 10) = 4540734 := by decide_cbv
private theorem subtotal11 : treePrefix 1 (rows.drop 11) = 2262913 := by decide_cbv
private theorem subtotal12 : treePrefix 1 (rows.drop 12) = 4510406 := by decide_cbv
private theorem subtotal13 : treePrefix 1 (rows.drop 13) = 2247383 := by decide_cbv
private theorem subtotal14 : treePrefix 1 (rows.drop 14) = 4478630 := by decide_cbv
private theorem subtotal15 : treePrefix 1 (rows.drop 15) = 2231147 := by decide_cbv
private theorem subtotal16 : treePrefix 1 (rows.drop 16) = 2222739 := by decide_cbv
private theorem subtotal17 : treePrefix 1 (rows.drop 17) = 4428188 := by decide_cbv
private theorem subtotal18 : treePrefix 1 (rows.drop 18) = 2205363 := by decide_cbv
private theorem subtotal19 : treePrefix 1 (rows.drop 19) = 2196403 := by decide_cbv
private theorem subtotal20 : treePrefix 1 (rows.drop 20) = 2187217 := by decide_cbv
private theorem subtotal21 : treePrefix 1 (rows.drop 21) = 2177808 := by decide_cbv
private theorem subtotal22 : treePrefix 1 (rows.drop 22) = 4336358 := by decide_cbv
private theorem subtotal23 : treePrefix 1 (rows.drop 23) = 2158486 := by decide_cbv
private theorem subtotal24 : treePrefix 1 (rows.drop 24) = 2148581 := by decide_cbv
private theorem subtotal25 : treePrefix 1 (rows.drop 25) = 2138467 := by decide_cbv
private theorem subtotal26 : treePrefix 1 (rows.drop 26) = 2128147 := by decide_cbv
private theorem subtotal27 : treePrefix 1 (rows.drop 27) = 2117624 := by decide_cbv
private theorem subtotal28 : treePrefix 1 (rows.drop 28) = 2106901 := by decide_cbv
private theorem subtotal29 : treePrefix 1 (rows.drop 29) = 2095981 := by decide_cbv
private theorem subtotal30 : treePrefix 1 (rows.drop 30) = 4169734 := by decide_cbv
private theorem subtotal31 : treePrefix 1 (rows.drop 31) = 2073723 := by decide_cbv
private theorem subtotal32 : treePrefix 1 (rows.drop 32) = 2062393 := by decide_cbv
private theorem subtotal33 : treePrefix 1 (rows.drop 33) = 2050880 := by decide_cbv
private theorem subtotal34 : treePrefix 1 (rows.drop 34) = 2039187 := by decide_cbv
private theorem subtotal35 : treePrefix 1 (rows.drop 35) = 2027317 := by decide_cbv
private theorem subtotal36 : treePrefix 1 (rows.drop 36) = 2015273 := by decide_cbv
private theorem subtotal37 : treePrefix 1 (rows.drop 37) = 2003058 := by decide_cbv
private theorem subtotal38 : treePrefix 1 (rows.drop 38) = 1990675 := by decide_cbv
private theorem subtotal39 : treePrefix 1 (rows.drop 39) = 1978127 := by decide_cbv
private theorem subtotal40 : treePrefix 1 (rows.drop 40) = 1965417 := by decide_cbv
private theorem subtotal41 : treePrefix 1 (rows.drop 41) = 1952548 := by decide_cbv
private theorem subtotal42 : treePrefix 1 (rows.drop 42) = 1939523 := by decide_cbv
private theorem subtotal43 : treePrefix 1 (rows.drop 43) = 1926345 := by decide_cbv
private theorem subtotal44 : treePrefix 1 (rows.drop 44) = 1913017 := by decide_cbv
private theorem subtotal45 : treePrefix 1 (rows.drop 45) = 1885747 := by decide_cbv
private theorem subtotal46 : treePrefix 1 (rows.drop 46) = 1871809 := by decide_cbv
private theorem subtotal47 : treePrefix 1 (rows.drop 47) = 1857731 := by decide_cbv
private theorem subtotal48 : treePrefix 1 (rows.drop 48) = 1843516 := by decide_cbv
private theorem subtotal49 : treePrefix 1 (rows.drop 49) = 1829167 := by decide_cbv
private theorem subtotal50 : treePrefix 1 (rows.drop 50) = 1814687 := by decide_cbv
private theorem subtotal51 : treePrefix 1 (rows.drop 51) = 1800079 := by decide_cbv
private theorem subtotal52 : treePrefix 1 (rows.drop 52) = 1785346 := by decide_cbv
private theorem subtotal53 : treePrefix 1 (rows.drop 53) = 1755332 := by decide_cbv
private theorem subtotal54 : treePrefix 1 (rows.drop 54) = 1740055 := by decide_cbv
private theorem subtotal55 : treePrefix 1 (rows.drop 55) = 1724663 := by decide_cbv
private theorem subtotal56 : treePrefix 1 (rows.drop 56) = 1709159 := by decide_cbv
private theorem subtotal57 : treePrefix 1 (rows.drop 57) = 1693546 := by decide_cbv
private theorem subtotal58 : treePrefix 1 (rows.drop 58) = 1661814 := by decide_cbv
private theorem subtotal59 : treePrefix 1 (rows.drop 59) = 1645699 := by decide_cbv
private theorem subtotal60 : treePrefix 1 (rows.drop 60) = 1629485 := by decide_cbv
private theorem subtotal61 : treePrefix 1 (rows.drop 61) = 1596577 := by decide_cbv
private theorem subtotal62 : treePrefix 1 (rows.drop 62) = 1579887 := by decide_cbv
private theorem subtotal63 : treePrefix 1 (rows.drop 63) = 1546045 := by decide_cbv
private theorem subtotal64 : treePrefix 1 (rows.drop 64) = 1528897 := by decide_cbv
private theorem subtotal65 : treePrefix 1 (rows.drop 65) = 1494157 := by decide_cbv
private theorem subtotal66 : treePrefix 1 (rows.drop 66) = 1476569 := by decide_cbv
private theorem subtotal67 : treePrefix 1 (rows.drop 67) = 1440967 := by decide_cbv
private theorem subtotal68 : treePrefix 1 (rows.drop 68) = 1422957 := by decide_cbv
private theorem subtotal69 : treePrefix 1 (rows.drop 69) = 1386529 := by decide_cbv
private theorem subtotal70 : treePrefix 1 (rows.drop 70) = 1368115 := by decide_cbv
private theorem subtotal71 : treePrefix 1 (rows.drop 71) = 1349640 := by decide_cbv
private theorem subtotal72 : treePrefix 1 (rows.drop 72) = 1312308 := by decide_cbv
private theorem subtotal73 : treePrefix 1 (rows.drop 73) = 1293455 := by decide_cbv
private theorem subtotal74 : treePrefix 1 (rows.drop 74) = 3766155 := by decide_cbv
private theorem subtotal75 : treePrefix 1 (rows.drop 75) = 0 := by decide_cbv
private theorem subtotal76 : treePrefix 1 (rows.drop 76) = 3251211 := by decide_cbv
private theorem subtotal77 : treePrefix 1 (rows.drop 77) = 0 := by decide_cbv
private theorem subtotal78 : treePrefix 1 (rows.drop 78) = 1045531 := by decide_cbv
private theorem subtotal79 : treePrefix 1 (rows.drop 79) = 0 := by decide_cbv
private theorem subtotal80 : treePrefix 1 (rows.drop 80) = 1026640 := by decide_cbv
private theorem subtotal81 : treePrefix 1 (rows.drop 81) = 0 := by decide_cbv
private theorem subtotal82 : treePrefix 1 (rows.drop 82) = 989280 := by decide_cbv
private theorem subtotal83 : treePrefix 1 (rows.drop 83) = 0 := by decide_cbv
private theorem subtotal84 : treePrefix 1 (rows.drop 84) = 970809 := by decide_cbv
private theorem subtotal85 : treePrefix 1 (rows.drop 85) = 0 := by decide_cbv
private theorem subtotal86 : treePrefix 1 (rows.drop 86) = 952546 := by decide_cbv
private theorem subtotal87 : treePrefix 1 (rows.drop 87) = 0 := by decide_cbv
private theorem subtotal88 : treePrefix 1 (rows.drop 88) = 916434 := by decide_cbv
private theorem subtotal89 : treePrefix 1 (rows.drop 89) = 0 := by decide_cbv
private theorem subtotal90 : treePrefix 1 (rows.drop 90) = 898583 := by decide_cbv
private theorem subtotal91 : treePrefix 1 (rows.drop 91) = 0 := by decide_cbv
private theorem subtotal92 : treePrefix 1 (rows.drop 92) = 863289 := by decide_cbv
private theorem subtotal93 : treePrefix 1 (rows.drop 93) = 0 := by decide_cbv
private theorem subtotal94 : treePrefix 1 (rows.drop 94) = 845844 := by decide_cbv
private theorem subtotal95 : treePrefix 1 (rows.drop 95) = 0 := by decide_cbv
private theorem subtotal96 : treePrefix 1 (rows.drop 96) = 811356 := by decide_cbv
private theorem subtotal97 : treePrefix 1 (rows.drop 97) = 0 := by decide_cbv
private theorem subtotal98 : treePrefix 1 (rows.drop 98) = 794311 := by decide_cbv
private theorem subtotal99 : treePrefix 1 (rows.drop 99) = 0 := by decide_cbv
private theorem subtotal100 : treePrefix 3 (rows.drop 100) = 1504583 := by decide_cbv
private theorem subtotal103 : treePrefix 3 (rows.drop 103) = 711054 := by decide_cbv
private theorem subtotal106 : treePrefix 3 (rows.drop 106) = 1373511 := by decide_cbv
private theorem subtotal109 : treePrefix 3 (rows.drop 109) = 646960 := by decide_cbv
private theorem subtotal112 : treePrefix 3 (rows.drop 112) = 1247035 := by decide_cbv
private theorem subtotal115 : treePrefix 3 (rows.drop 115) = 600450 := by decide_cbv
private theorem subtotal118 : treePrefix 3 (rows.drop 118) = 1140750 := by decide_cbv
private theorem subtotal121 : treePrefix 3 (rows.drop 121) = 540668 := by decide_cbv
private theorem subtotal124 : treePrefix 3 (rows.drop 124) = 1037777 := by decide_cbv
private theorem subtotal127 : treePrefix 3 (rows.drop 127) = 497470 := by decide_cbv
private theorem subtotal130 : treePrefix 3 (rows.drop 130) = 952998 := by decide_cbv
private theorem subtotal133 : treePrefix 3 (rows.drop 133) = 455883 := by decide_cbv
private theorem subtotal136 : treePrefix 3 (rows.drop 136) = 844395 := by decide_cbv
private theorem subtotal139 : treePrefix 3 (rows.drop 139) = 402368 := by decide_cbv
private theorem subtotal142 : treePrefix 3 (rows.drop 142) = 765937 := by decide_cbv
private theorem subtotal145 : treePrefix 3 (rows.drop 145) = 363910 := by decide_cbv
private theorem subtotal148 : treePrefix 3 (rows.drop 148) = 690548 := by decide_cbv
private theorem subtotal151 : treePrefix 3 (rows.drop 151) = 326973 := by decide_cbv
private theorem subtotal154 : treePrefix 3 (rows.drop 154) = 618174 := by decide_cbv
private theorem subtotal157 : treePrefix 3 (rows.drop 157) = 291530 := by decide_cbv
private theorem subtotal160 : treePrefix 3 (rows.drop 160) = 548761 := by decide_cbv
private theorem subtotal163 : treePrefix 3 (rows.drop 163) = 515108 := by decide_cbv
private theorem subtotal166 : treePrefix 3 (rows.drop 166) = 482735 := by decide_cbv
private theorem subtotal169 : treePrefix 3 (rows.drop 169) = 225498 := by decide_cbv
private theorem subtotal172 : treePrefix 3 (rows.drop 172) = 420042 := by decide_cbv
private theorem subtotal175 : treePrefix 3 (rows.drop 175) = 194855 := by decide_cbv
private theorem subtotal178 : treePrefix 3 (rows.drop 178) = 535346 := by decide_cbv
private theorem subtotal181 : treePrefix 3 (rows.drop 181) = 165750 := by decide_cbv
private theorem subtotal184 : treePrefix 3 (rows.drop 184) = 303759 := by decide_cbv
private theorem subtotal187 : treePrefix 3 (rows.drop 187) = 138308 := by decide_cbv
private theorem subtotal190 : treePrefix 10 (rows.drop 190) = 797014 := by decide_cbv
private theorem subtotal200 : treePrefix 10 (rows.drop 200) = 589616 := by decide_cbv
private theorem subtotal210 : treePrefix 10 (rows.drop 210) = 273104 := by decide_cbv
private theorem subtotal220 : treePrefix 10 (rows.drop 220) = 54022 := by decide_cbv
private theorem subtotal230 : treePrefix 10 (rows.drop 230) = 0 := by decide_cbv
private theorem subtotal240 : treePrefix 10 (rows.drop 240) = 0 := by decide_cbv
private theorem subtotal250 : treePrefix 10 (rows.drop 250) = 0 := by decide_cbv
private theorem subtotal260 : treePrefix 10 (rows.drop 260) = 0 := by decide_cbv
private theorem subtotal270 : treePrefix 10 (rows.drop 270) = 0 := by decide_cbv
private theorem subtotal280 : treePrefix 10 (rows.drop 280) = 0 := by decide_cbv
private theorem subtotal290 : treePrefix 10 (rows.drop 290) = 0 := by decide_cbv

theorem score_exact : runScore rows = 299841229 := by
  have tail300 : runScore (rows.drop 300) = 0 :=
    congrArg runScore (List.drop_eq_nil_of_le rows_length.le)
  have tail290 := score_step subtotal290 tail300
  have tail280 := score_step subtotal280 tail290
  have tail270 := score_step subtotal270 tail280
  have tail260 := score_step subtotal260 tail270
  have tail250 := score_step subtotal250 tail260
  have tail240 := score_step subtotal240 tail250
  have tail230 := score_step subtotal230 tail240
  have tail220 := score_step subtotal220 tail230
  have tail210 := score_step subtotal210 tail220
  have tail200 := score_step subtotal200 tail210
  have tail190 := score_step subtotal190 tail200
  have tail187 := score_step subtotal187 tail190
  have tail184 := score_step subtotal184 tail187
  have tail181 := score_step subtotal181 tail184
  have tail178 := score_step subtotal178 tail181
  have tail175 := score_step subtotal175 tail178
  have tail172 := score_step subtotal172 tail175
  have tail169 := score_step subtotal169 tail172
  have tail166 := score_step subtotal166 tail169
  have tail163 := score_step subtotal163 tail166
  have tail160 := score_step subtotal160 tail163
  have tail157 := score_step subtotal157 tail160
  have tail154 := score_step subtotal154 tail157
  have tail151 := score_step subtotal151 tail154
  have tail148 := score_step subtotal148 tail151
  have tail145 := score_step subtotal145 tail148
  have tail142 := score_step subtotal142 tail145
  have tail139 := score_step subtotal139 tail142
  have tail136 := score_step subtotal136 tail139
  have tail133 := score_step subtotal133 tail136
  have tail130 := score_step subtotal130 tail133
  have tail127 := score_step subtotal127 tail130
  have tail124 := score_step subtotal124 tail127
  have tail121 := score_step subtotal121 tail124
  have tail118 := score_step subtotal118 tail121
  have tail115 := score_step subtotal115 tail118
  have tail112 := score_step subtotal112 tail115
  have tail109 := score_step subtotal109 tail112
  have tail106 := score_step subtotal106 tail109
  have tail103 := score_step subtotal103 tail106
  have tail100 := score_step subtotal100 tail103
  have tail99 := score_step subtotal99 tail100
  have tail98 := score_step subtotal98 tail99
  have tail97 := score_step subtotal97 tail98
  have tail96 := score_step subtotal96 tail97
  have tail95 := score_step subtotal95 tail96
  have tail94 := score_step subtotal94 tail95
  have tail93 := score_step subtotal93 tail94
  have tail92 := score_step subtotal92 tail93
  have tail91 := score_step subtotal91 tail92
  have tail90 := score_step subtotal90 tail91
  have tail89 := score_step subtotal89 tail90
  have tail88 := score_step subtotal88 tail89
  have tail87 := score_step subtotal87 tail88
  have tail86 := score_step subtotal86 tail87
  have tail85 := score_step subtotal85 tail86
  have tail84 := score_step subtotal84 tail85
  have tail83 := score_step subtotal83 tail84
  have tail82 := score_step subtotal82 tail83
  have tail81 := score_step subtotal81 tail82
  have tail80 := score_step subtotal80 tail81
  have tail79 := score_step subtotal79 tail80
  have tail78 := score_step subtotal78 tail79
  have tail77 := score_step subtotal77 tail78
  have tail76 := score_step subtotal76 tail77
  have tail75 := score_step subtotal75 tail76
  have tail74 := score_step subtotal74 tail75
  have tail73 := score_step subtotal73 tail74
  have tail72 := score_step subtotal72 tail73
  have tail71 := score_step subtotal71 tail72
  have tail70 := score_step subtotal70 tail71
  have tail69 := score_step subtotal69 tail70
  have tail68 := score_step subtotal68 tail69
  have tail67 := score_step subtotal67 tail68
  have tail66 := score_step subtotal66 tail67
  have tail65 := score_step subtotal65 tail66
  have tail64 := score_step subtotal64 tail65
  have tail63 := score_step subtotal63 tail64
  have tail62 := score_step subtotal62 tail63
  have tail61 := score_step subtotal61 tail62
  have tail60 := score_step subtotal60 tail61
  have tail59 := score_step subtotal59 tail60
  have tail58 := score_step subtotal58 tail59
  have tail57 := score_step subtotal57 tail58
  have tail56 := score_step subtotal56 tail57
  have tail55 := score_step subtotal55 tail56
  have tail54 := score_step subtotal54 tail55
  have tail53 := score_step subtotal53 tail54
  have tail52 := score_step subtotal52 tail53
  have tail51 := score_step subtotal51 tail52
  have tail50 := score_step subtotal50 tail51
  have tail49 := score_step subtotal49 tail50
  have tail48 := score_step subtotal48 tail49
  have tail47 := score_step subtotal47 tail48
  have tail46 := score_step subtotal46 tail47
  have tail45 := score_step subtotal45 tail46
  have tail44 := score_step subtotal44 tail45
  have tail43 := score_step subtotal43 tail44
  have tail42 := score_step subtotal42 tail43
  have tail41 := score_step subtotal41 tail42
  have tail40 := score_step subtotal40 tail41
  have tail39 := score_step subtotal39 tail40
  have tail38 := score_step subtotal38 tail39
  have tail37 := score_step subtotal37 tail38
  have tail36 := score_step subtotal36 tail37
  have tail35 := score_step subtotal35 tail36
  have tail34 := score_step subtotal34 tail35
  have tail33 := score_step subtotal33 tail34
  have tail32 := score_step subtotal32 tail33
  have tail31 := score_step subtotal31 tail32
  have tail30 := score_step subtotal30 tail31
  have tail29 := score_step subtotal29 tail30
  have tail28 := score_step subtotal28 tail29
  have tail27 := score_step subtotal27 tail28
  have tail26 := score_step subtotal26 tail27
  have tail25 := score_step subtotal25 tail26
  have tail24 := score_step subtotal24 tail25
  have tail23 := score_step subtotal23 tail24
  have tail22 := score_step subtotal22 tail23
  have tail21 := score_step subtotal21 tail22
  have tail20 := score_step subtotal20 tail21
  have tail19 := score_step subtotal19 tail20
  have tail18 := score_step subtotal18 tail19
  have tail17 := score_step subtotal17 tail18
  have tail16 := score_step subtotal16 tail17
  have tail15 := score_step subtotal15 tail16
  have tail14 := score_step subtotal14 tail15
  have tail13 := score_step subtotal13 tail14
  have tail12 := score_step subtotal12 tail13
  have tail11 := score_step subtotal11 tail12
  have tail10 := score_step subtotal10 tail11
  have tail9 := score_step subtotal9 tail10
  have tail8 := score_step subtotal8 tail9
  have tail7 := score_step subtotal7 tail8
  have tail6 := score_step subtotal6 tail7
  have tail5 := score_step subtotal5 tail6
  have tail4 := score_step subtotal4 tail5
  have tail3 := score_step subtotal3 tail4
  have tail2 := score_step subtotal2 tail3
  have tail1 := score_step subtotal1 tail2
  have tail0 := score_step subtotal0 tail1
  exact tail0

end

theorem num_template : num template = 24*299841229/(512:ℝ)^4 :=
  num_template_from_score score_exact

theorem template_limiting_density :
    Tendsto (fun k => density (levels template k)) atTop (𝓝 (299841229/2862792864)) := by
  have h := selfSimilar_density template weight_lt_one
  rw [num_template,fourth_template] at h
  convert h using 1
  norm_num

end RunTemplate


namespace RunTemplate

/-- Every strict lower threshold for the claimed rational bound is attained
at arbitrarily large lengths, using the ordinary binomial pattern density. -/
theorem ordinary_packing_lower_bound {z : ℝ} (hz : z < 299841229/2862792864) (N : Nat) :
    ∃ m ≥ N, ∃ p : Equiv.Perm (Fin m), z < (ordinaryDensity p : ℝ) := by
  refine selfSimilar_ordinary_lower_bound template (fun i => (row i).2) total_nat
    (by decide : 0 < 512) (fun _ => rfl) weight_lt_one ?_ N
  rw [num_template, fourth_template]
  convert hz using 1
  norm_num

theorem arbitrarily_large_permutations_beat_joined (N : Nat) :
    ∃ m ≥ N, ∃ p : Equiv.Perm (Fin m), joinedPublishedRate < (ordinaryDensity p : ℝ) :=
  ordinary_packing_lower_bound (joinedPublishedRate_bounds.2.trans (by norm_num)) N

theorem arbitrarily_large_permutations_beat_conjecture (N : Nat) :
    ∃ m ≥ N, ∃ p : Equiv.Perm (Fin m),
      (1047360252660355/10^16 : ℝ) < (ordinaryDensity p : ℝ) :=
  ordinary_packing_lower_bound (by norm_num) N

end RunTemplate

/-- The largest ordinary density among permutations of exactly n entries. -/
noncomputable def maximalDensity (n : Nat) : ℝ := by
  classical
  exact Finset.univ.sup' ⟨Equiv.refl (Fin n), Finset.mem_univ _⟩
    (fun p : Equiv.Perm (Fin n) => (ordinaryDensity p : ℝ))

theorem ordinaryDensity_le_maximalDensity {n : Nat} (p : Equiv.Perm (Fin n)) :
    (ordinaryDensity p : ℝ) ≤ maximalDensity n := by
  classical
  exact Finset.le_sup' (fun s : Equiv.Perm (Fin n) => (ordinaryDensity s : ℝ)) (Finset.mem_univ p)

/-- Any limit of the usual finite maxima is at least the exact run-template rate. -/
theorem packing_limit_lower_bound {d : ℝ} (hd : Tendsto maximalDensity atTop (𝓝 d)) :
    (299841229/2862792864 : ℝ) ≤ d := by
  by_contra! h
  obtain ⟨z,hdz,hz⟩ := exists_between h
  have he : ∀ᶠ n : Nat in atTop, maximalDensity n < z := hd (Iio_mem_nhds hdz)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 he
  obtain ⟨m,hm,p,hp⟩ := RunTemplate.ordinary_packing_lower_bound hz N
  exact (not_lt_of_ge (hp.le.trans (ordinaryDensity_le_maximalDensity p))) (hN m hm)

/-- The decimal upper endpoint printed in the conjecture cannot even bound a limiting maximum. -/
theorem disproves_packing_density_conjecture {d : ℝ}
    (hd : d ≤ 1047360252660355/10^16) : ¬ Tendsto maximalDensity atTop (𝓝 d) := by
  intro h
  have hbad := (packing_limit_lower_bound h).trans hd
  norm_num at hbad

theorem joined_rate_is_not_packing_limit : ¬ Tendsto maximalDensity atTop (𝓝 joinedPublishedRate) := by
  intro h
  exact (not_lt_of_ge (packing_limit_lower_bound h)) (joinedPublishedRate_bounds.2.trans (by norm_num))



/-- The two polygon witnesses beat even the continuously joined interpretation
of the displayed endpoints. The latter itself exceeds the printed conjecture. -/
theorem exact_witness_comparison :
    (1047360252660355/10^16 : ℝ) < joinedPublishedRate ∧
    joinedPublishedRate < 27925162559 / 266617252625 ∧
    (27925162559 / 266617252625 : ℝ) <
      418882973197027777897099 / 3999266308342047333395184 :=
  ⟨joinedPublishedRate_bounds.1, joinedPublishedRate_bounds.2.trans (by norm_num), by norm_num⟩

/-- The universal upper bound in the numerical clause already fails on
the subclass of recursive four-segment polygons. -/
theorem disproves_numerical_bound :
    ∃ (q : ℕ) (v : List FourSegment.Vertex) (d : ℝ),
      FourSegment.admissible q v = true ∧ FourSegment.isolated q v = true ∧
      HasSum (FourSegment.levelSuccess q v) d ∧
      (1047360252660355/10^16 : ℝ) < d :=
  ⟨1000, FourSegment.fiveVertices, _, FourSegment.five_admissible,
    FourSegment.five_geometry.1, FourSegment.five_limiting_density, by norm_num⟩

theorem finite_lift_beats_joined :
    joinedPublishedRate < ((FiniteWitness.liftRate FiniteWitness.word : ℚ) : ℝ) := by
  rw [FiniteWitness.finite_lift_rate]
  exact joinedPublishedRate_bounds.2.trans (by norm_num)

end PresuttiStromquist2413
end

#print axioms PresuttiStromquist2413.isSimple_2413
#print axioms PresuttiStromquist2413.num_eq_weighted_count
#print axioms PresuttiStromquist2413.substitution_density
#print axioms PresuttiStromquist2413.equalWeights_num
#print axioms PresuttiStromquist2413.level_succ
#print axioms PresuttiStromquist2413.fourth_lt_one
#print axioms PresuttiStromquist2413.selfSimilar_density
#print axioms PresuttiStromquist2413.levels_y_order
#print axioms PresuttiStromquist2413.levels_position_order
#print axioms PresuttiStromquist2413.full_mass_levels
#print axioms PresuttiStromquist2413.selfSimilar_density_all
#print axioms PresuttiStromquist2413.FiniteWitness.rankBy_lt
#print axioms PresuttiStromquist2413.rational_replication
#print axioms PresuttiStromquist2413.rational_replication_unbounded
#print axioms PresuttiStromquist2413.rational_level_template
#print axioms PresuttiStromquist2413.selfSimilar_ordinary_lower_bound
#print axioms PresuttiStromquist2413.RunTemplate.rows_length
#print axioms PresuttiStromquist2413.RunTemplate.ofFn_row
#print axioms PresuttiStromquist2413.RunTemplate.perm_val
#print axioms PresuttiStromquist2413.RunTemplate.fourth_template
#print axioms PresuttiStromquist2413.RunTemplate.weight_lt_one
#print axioms PresuttiStromquist2413.RunTemplate.num_template_from_score
#print axioms PresuttiStromquist2413.RunTemplate.rangeTriple_eq
#print axioms PresuttiStromquist2413.FourSegment.seven_color_pairs
#print axioms PresuttiStromquist2413.FourSegment.five_admissible
#print axioms PresuttiStromquist2413.FourSegment.five_cross_count
#print axioms PresuttiStromquist2413.FourSegment.five_rate_den
#print axioms PresuttiStromquist2413.FourSegment.five_vertex_rate
#print axioms PresuttiStromquist2413.FourSegment.sixtyEight_admissible
#print axioms PresuttiStromquist2413.FourSegment.sixtyEight_cross_count
#print axioms PresuttiStromquist2413.FourSegment.sixtyEight_rate_den
#print axioms PresuttiStromquist2413.FourSegment.sixtyEight_vertex_rate
#print axioms PresuttiStromquist2413.FourSegment.crossCount_eq_successfulSampleCount
#print axioms PresuttiStromquist2413.FourSegment.strip_noGaps
#print axioms PresuttiStromquist2413.FourSegment.box_dichotomy
#print axioms PresuttiStromquist2413.FourSegment.five_geometry
#print axioms PresuttiStromquist2413.FourSegment.sixtyEight_geometry
#print axioms PresuttiStromquist2413.FourSegment.five_limiting_density
#print axioms PresuttiStromquist2413.FourSegment.sixtyEight_limiting_density
#print axioms PresuttiStromquist2413.FourSegment.wordStep_cardinality
#print axioms PresuttiStromquist2413.FourSegment.stripHistory_card
#print axioms PresuttiStromquist2413.FourSegment.successfulAssignment_card
#print axioms PresuttiStromquist2413.FourSegment.five_labelled_count
#print axioms PresuttiStromquist2413.FourSegment.sixtyEight_labelled_count
#print axioms PresuttiStromquist2413.FourSegment.firstHitAssignment_probability
#print axioms PresuttiStromquist2413.FourSegment.five_first_hit_density
#print axioms PresuttiStromquist2413.FourSegment.sixtyEight_first_hit_density
#print axioms PresuttiStromquist2413.published_parameters_inconsistent
#print axioms PresuttiStromquist2413.joinedPublishedRate_bounds
#print axioms PresuttiStromquist2413.psCandidate_profile
#print axioms PresuttiStromquist2413.psDeform_admissible
#print axioms PresuttiStromquist2413.psPhi_uniform_lipschitz
#print axioms PresuttiStromquist2413.psPhi_quadratic
#print axioms PresuttiStromquist2413.ps_directional_derivative
#print axioms PresuttiStromquist2413.ps_not_local_maximum
#print axioms PresuttiStromquist2413.psCandidate_not_local_maximum
#print axioms PresuttiStromquist2413.joinedPublishedRate_fixed_point
#print axioms PresuttiStromquist2413.joinedPublishedRate_not_local_maximum
#print axioms PresuttiStromquist2413.FiniteWitness.orderedSelection_x_order
#print axioms PresuttiStromquist2413.FiniteWitness.geometricSuccess_eq_word_test
#print axioms PresuttiStromquist2413.FiniteWitness.finite_selection_geometry
#print axioms PresuttiStromquist2413.FiniteWitness.geometric_hit_iff_listed
#print axioms PresuttiStromquist2413.FiniteWitness.indexMultiplicity_eq
#print axioms PresuttiStromquist2413.FiniteWitness.geometricHits_eq
#print axioms PresuttiStromquist2413.FiniteWitness.finite_axes_injective
#print axioms PresuttiStromquist2413.FiniteWitness.permutation512_occurs
#print axioms PresuttiStromquist2413.FiniteWitness.finite_selection_count
#print axioms PresuttiStromquist2413.FiniteWitness.ordinary_permutation_count
#print axioms PresuttiStromquist2413.FiniteWitness.run_projections
#print axioms PresuttiStromquist2413.FiniteWitness.run_monotone
#print axioms PresuttiStromquist2413.FiniteWitness.finite_run_sizes
#print axioms PresuttiStromquist2413.FiniteWitness.finite_lift_rate
#print axioms PresuttiStromquist2413.FiniteWitness.finite_lift_series
#print axioms PresuttiStromquist2413.FourSegment.physical_sample_ranking
#print axioms PresuttiStromquist2413.RunTemplate.score_exact
#print axioms PresuttiStromquist2413.RunTemplate.num_template
#print axioms PresuttiStromquist2413.RunTemplate.template_limiting_density
#print axioms PresuttiStromquist2413.RunTemplate.ordinary_packing_lower_bound
#print axioms PresuttiStromquist2413.RunTemplate.arbitrarily_large_permutations_beat_joined
#print axioms PresuttiStromquist2413.RunTemplate.arbitrarily_large_permutations_beat_conjecture
#print axioms PresuttiStromquist2413.ordinaryDensity_le_maximalDensity
#print axioms PresuttiStromquist2413.packing_limit_lower_bound
#print axioms PresuttiStromquist2413.disproves_packing_density_conjecture
#print axioms PresuttiStromquist2413.joined_rate_is_not_packing_limit
#print axioms PresuttiStromquist2413.exact_witness_comparison
#print axioms PresuttiStromquist2413.disproves_numerical_bound
#print axioms PresuttiStromquist2413.finite_lift_beats_joined
