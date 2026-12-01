import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Parity
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.NormNum

/-!
# Domination on the reflected four-row path bundle

The columns form a cycle with a reflected seam. On four columns, all four
domination parameters from Section 5 of *On 2-domination and
2-rainbow domination of cylindrical graphs* (2025), equal seven.
-/

namespace ZerovnikMobius

abbrev Vertex (n : ℕ) := Fin 4 × Fin n

/-- Along the seam, row `i` of the last column meets row `3 - i` of the first. -/
def Adj {n : ℕ} (v w : Vertex n) : Prop :=
  (v.2 = w.2 ∧ (v.1.val + 1 = w.1.val ∨ w.1.val + 1 = v.1.val)) ∨
  (v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val)) ∨
  (v.1.val + w.1.val = 3 ∧
    ((v.2.val + 1 = n ∧ w.2.val = 0) ∨ (w.2.val + 1 = n ∧ v.2.val = 0)))

instance {n} (v w : Vertex n) : Decidable (Adj v w) := by unfold Adj; infer_instance

/-- The finite counterexample as a simple undirected graph. -/
def G : SimpleGraph (Vertex 4) where
  Adj := Adj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

def neighbors {n} (v : Vertex n) : Finset (Vertex n) := Finset.univ.filter (Adj v)

def Weak {n} (f : Vertex n → ℕ) : Prop :=
  (∀ v, f v ≤ 2) ∧ ∀ v, f v = 0 → 2 ≤ ∑ w ∈ neighbors v, f w

def Ordinary {n} (s : Finset (Vertex n)) : Prop :=
  ∀ v, v ∉ s → 2 ≤ ((neighbors v) ∩ s).card

def Rainbow {n} (f : Vertex n → Finset (Fin 2)) : Prop :=
  ∀ v, f v = ∅ → ∀ c, ∃ w, Adj v w ∧ c ∈ f w

def SingletonRainbow {n} (f : Vertex n → Finset (Fin 2)) : Prop :=
  Rainbow f ∧ ∀ v, (f v).card ≤ 1

def rainbowWeight {n} (f : Vertex n → Finset (Fin 2)) : ℕ := ∑ v, (f v).card

/-- Rows of the singleton coloring, with digits zero (empty), one and two. -/
def witness (v : Vertex 4) : Finset (Fin 2) :=
  match (![![0,2,0,1], ![0,0,1,0], ![1,0,0,2], ![0,2,0,1]] v.1 v.2 : ℕ) with
  | 1 => {0}
  | 2 => {1}
  | _ => ∅

theorem witness_valid : SingletonRainbow witness := by
  unfold SingletonRainbow Rainbow
  decide

theorem witness_weight : rainbowWeight witness = 7 := by decide

/-- The diagonal coefficient two also enforces the constraint at selected sites. -/
private def coeff (v w : Vertex 4) : ℕ :=
  (if v = w then 2 else 0) + (if Adj v w then 1 else 0)

private def multiplier (v : Vertex 4) : ℕ :=
  if v.1.val = 0 ∨ v.1.val = 3 then 4 else 3

private theorem load_eq (f : Vertex 4 → ℕ) (v : Vertex 4) :
    ∑ w, coeff v w * f w = 2 * f v + ∑ w ∈ neighbors v, f w := by
  simp [coeff, add_mul, ite_mul, Finset.sum_add_distrib, neighbors, Finset.sum_filter]

private theorem column_sum :
    ∀ w : Vertex 4, ∑ v, multiplier v * coeff v w = 19 := by decide

private theorem total_multiplier : (∑ v : Vertex 4, multiplier v) = 56 := by decide

/-- Integer slack in the weighted sum is either zero or at least three. -/
theorem weak_lower (f : Vertex 4 → ℕ) (hf : Weak f) : 7 ≤ ∑ w, f w := by
  let load := fun v : Vertex 4 => ∑ w, coeff v w * f w
  have hmin (v) : 2 ≤ load v := by
    dsimp [load]
    rw [load_eq]
    by_cases h : f v = 0
    · simpa [h] using hf.2 v h
    · omega
  let slack := fun v => load v - 2
  have hload (v) : load v = 2 + slack v := by
    have := hmin v
    dsimp [slack]
    omega
  have balance : 19 * (∑ w, f w) = 112 + ∑ v, multiplier v * slack v := by
    calc
      19 * (∑ w, f w) = ∑ w, (∑ v, multiplier v * coeff v w) * f w := by
        simp [column_sum, Finset.mul_sum]
      _ = ∑ v, multiplier v * load v := by
        simp only [load, Finset.sum_mul, Finset.mul_sum, Nat.mul_assoc]
        rw [Finset.sum_comm]
      _ = _ := by
        simp only [hload, Nat.mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          total_multiplier]
        norm_num
  by_contra! hsmall
  have hsum : (∑ v, multiplier v * slack v) = 2 := by omega
  have hz (v : Vertex 4) : slack v = 0 := by
    have hle := Finset.single_le_sum
      (f := fun u => multiplier u * slack u) (fun u _ => Nat.zero_le _) (Finset.mem_univ v)
    rw [hsum] at hle
    unfold multiplier at hle
    split at hle <;> omega
  simp [hz] at hsum

private def indicator {n} (s : Finset (Vertex n)) (v : Vertex n) : ℕ :=
  if v ∈ s then 1 else 0

private theorem indicator_weight {n} (s : Finset (Vertex n)) :
    ∑ v, indicator s v = s.card := by simp [indicator]

private theorem ordinary_to_weak {n} (s : Finset (Vertex n)) (hs : Ordinary s) :
    Weak (indicator s) := by
  constructor
  · intro v
    unfold indicator
    split <;> decide
  · intro v hv
    have h : v ∉ s := by simpa [indicator] using hv
    simpa [indicator, Finset.filter_mem_eq_inter] using hs v h

private theorem rainbow_to_weak {n} (f : Vertex n → Finset (Fin 2)) (hf : Rainbow f) :
    Weak (fun v => (f v).card) := by
  constructor
  · intro v
    simpa using Finset.card_le_univ (f v)
  · intro v hv
    have hall : (neighbors v).biUnion f = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro c
      obtain ⟨w, hw, hc⟩ := hf v (Finset.card_eq_zero.mp hv) c
      exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hc⟩
    have := Finset.card_biUnion_le (s := neighbors v) (t := f)
    simpa [hall] using this

/-- Each least-weight assertion includes both attainability and optimality. -/
theorem four_minima :
    IsLeast {k : ℕ | ∃ f : Vertex 4 → ℕ, Weak f ∧ ∑ v, f v = k} 7 ∧
    IsLeast {k : ℕ | ∃ s : Finset (Vertex 4), Ordinary s ∧ s.card = k} 7 ∧
    IsLeast {k : ℕ | ∃ f : Vertex 4 → Finset (Fin 2), Rainbow f ∧ rainbowWeight f = k} 7 ∧
    IsLeast {k : ℕ | ∃ f : Vertex 4 → Finset (Fin 2), SingletonRainbow f ∧ rainbowWeight f = k} 7 := by
  have hw := rainbow_to_weak witness witness_valid.1
  let s : Finset (Vertex 4) := Finset.univ.filter (fun v => witness v ≠ ∅)
  have hs : Ordinary s := by unfold Ordinary; decide
  have hsc : s.card = 7 := by decide
  refine ⟨⟨⟨_, hw, witness_weight⟩, ?_⟩, ⟨⟨s, hs, hsc⟩, ?_⟩,
    ⟨⟨witness, witness_valid.1, witness_weight⟩, ?_⟩,
    ⟨⟨witness, witness_valid, witness_weight⟩, ?_⟩⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact weak_lower f hf
  · rintro _ ⟨t, ht, rfl⟩
    simpa [indicator_weight] using weak_lower _ (ordinary_to_weak t ht)
  · rintro _ ⟨f, hf, rfl⟩
    exact weak_lower _ (rainbow_to_weak f hf)
  · rintro _ ⟨f, hf, rfl⟩
    exact weak_lower _ (rainbow_to_weak f hf.1)

end ZerovnikMobius

#print axioms ZerovnikMobius.witness_valid
#print axioms ZerovnikMobius.witness_weight
#print axioms ZerovnikMobius.weak_lower
#print axioms ZerovnikMobius.four_minima

namespace ZerovnikMobius

/-- A Roman function defends each vacant vertex by a neighbor of weight two. -/
def Roman {n} (f : Vertex n → ℕ) : Prop :=
  (∀ v, f v ≤ 2) ∧ ∀ v, f v = 0 → ∃ w, Adj v w ∧ f w = 2

/-- Move one guard from the occupied site `w` to the vacant site `v`. -/
def transfer {n} (f : Vertex n → ℕ) (w v u : Vertex n) : ℕ :=
  if u = v then f u + 1 else if u = w then f u - 1 else f u

/-- In weak Roman domination the move must leave a dominating support. -/
def WeakRoman {n} (f : Vertex n → ℕ) : Prop :=
  (∀ v, f v ≤ 2) ∧ ∀ v, f v = 0 →
    ∃ w, Adj v w ∧ 0 < f w ∧ ∀ u, transfer f w v u = 0 →
      ∃ z, Adj u z ∧ 0 < transfer f w v z

/-- Roman and weak Roman domination are distinct parameters from weak 2-domination. -/
theorem roman_witness :
    ∃ f : Vertex 4 → ℕ, Roman f ∧ ∑ v, f v = 8 := by
  let f (v : Vertex 4) : ℕ :=
    if 4 * v.1.val + v.2.val ∈ ([0, 3, 9, 10] : List ℕ) then 2 else 0
  refine ⟨f, ?_, ?_⟩
  · unfold Roman
    decide
  · decide

theorem weakRoman_witness :
    ∃ f : Vertex 4 → ℕ, WeakRoman f ∧ ∑ v, f v = 6 := by
  let f (v : Vertex 4) : ℕ :=
    if 4 * v.1.val + v.2.val ∈ ([0, 1, 4, 7, 10, 13] : List ℕ) then 1 else 0
  refine ⟨f, ?_, ?_⟩
  · unfold WeakRoman
    decide
  · decide

end ZerovnikMobius

#print axioms ZerovnikMobius.roman_witness
#print axioms ZerovnikMobius.weakRoman_witness

namespace ZerovnikMobius

/-- Two consecutive blocks, the second read with its rows reversed. -/
def periodColor (r : Fin 4) (t : Fin 8) : Finset (Fin 2) :=
  witness (if t.val < 4 then r else Fin.rev r, ⟨t.val % 4, by omega⟩)

def phase (j : ℕ) : Fin 8 := ⟨j % 8, by omega⟩

/-- Color an actual row and column of the long band. -/
def liftColor {n : ℕ} (v : Vertex n) : Finset (Fin 2) :=
  periodColor v.1 (phase v.2.val)

private theorem period_local : ∀ (r : Fin 4) (t : Fin 8) (c : Fin 2),
    periodColor r t = ∅ →
    (∃ s : Fin 4, (r.val + 1 = s.val ∨ s.val + 1 = r.val) ∧ c ∈ periodColor s t) ∨
      c ∈ periodColor r (phase (t.val + 1)) ∨
      c ∈ periodColor r (phase (t.val + 7)) := by decide

private theorem period_seam_right : ∀ r : Fin 4,
    periodColor (Fin.rev r) (phase 0) = periodColor r (phase 4) := by decide

private theorem period_seam_left : ∀ r : Fin 4,
    periodColor (Fin.rev r) (phase 3) = periodColor r (phase 7) := by decide

private theorem rev_sum : ∀ r : Fin 4, r.val + r.rev.val = 3 := by decide

private theorem right_color {k : ℕ} (hk : Odd k) (r : Fin 4) (j : Fin (4*k)) :
    ∃ w : Vertex (4*k), Adj (r,j) w ∧
      liftColor w = periodColor r (phase ((phase j.val).val + 1)) := by
  rcases hk with ⟨a, ha⟩
  have hj := j.isLt
  by_cases h : j.val + 1 < 4*k
  · refine ⟨(r, ⟨j.val + 1, h⟩), ?_, ?_⟩
    · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · unfold liftColor
      congr 1
      apply Fin.ext
      simp only [phase]
      omega
  · refine ⟨(Fin.rev r, ⟨0, by omega⟩), ?_, ?_⟩
    · exact Or.inr (Or.inr ⟨rev_sum r, Or.inl ⟨by dsimp; omega, rfl⟩⟩)
    · have ht : phase j.val = 3 := Fin.ext (by dsimp [phase]; omega)
      rw [ht]
      exact period_seam_right r

private theorem left_color {k : ℕ} (hk : Odd k) (r : Fin 4) (j : Fin (4*k)) :
    ∃ w : Vertex (4*k), Adj (r,j) w ∧
      liftColor w = periodColor r (phase ((phase j.val).val + 7)) := by
  rcases hk with ⟨a, ha⟩
  have hj := j.isLt
  by_cases h : j.val = 0
  · refine ⟨(Fin.rev r, ⟨4*k-1, by omega⟩), ?_, ?_⟩
    · exact Or.inr (Or.inr ⟨rev_sum r, Or.inr ⟨by dsimp; omega, h⟩⟩)
    · have ht : phase (4*k-1) = phase 3 := Fin.ext (by dsimp [phase]; omega)
      change periodColor (Fin.rev r) (phase (4*k-1)) = _
      rw [ht, h]
      exact period_seam_left r
  · refine ⟨(r, ⟨j.val-1, by omega⟩), ?_, ?_⟩
    · exact Or.inr (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩)
    · unfold liftColor
      congr 1
      apply Fin.ext
      simp only [phase]
      omega

theorem lift_singletonRainbow {k : ℕ} (hk : Odd k) :
    SingletonRainbow (liftColor (n := 4*k)) := by
  constructor
  · intro ⟨r, j⟩ hv c
    rcases period_local r (phase j.val) c hv with ⟨s, hs, hc⟩ | hr | hl
    · refine ⟨(s,j), ?_, hc⟩
      exact Or.inl ⟨rfl, hs⟩
    · obtain ⟨w, hw, he⟩ := right_color hk r j
      exact ⟨w, hw, he ▸ hr⟩
    · obtain ⟨w, hw, he⟩ := left_color hk r j
      exact ⟨w, hw, he ▸ hl⟩
  · have h : ∀ (r : Fin 4) (t : Fin 8), (periodColor r t).card ≤ 1 := by decide
    exact fun v => h v.1 (phase v.2.val)

private theorem block_weight (b : ℕ) :
    ∑ (r : Fin 4), ∑ (j : Fin 4), (periodColor r (phase (4*b+j.val))).card = 7 := by
  have h : ∀ j : Fin 4, phase (4*b+j.val) =
      if b % 2 = 0 then phase j.val else phase (4+j.val) := by
    intro j
    have hj := j.isLt
    split <;> apply Fin.ext <;> dsimp [phase] <;> omega
  simp_rw [h]
  by_cases hb : b % 2 = 0
  · simp only [hb, ite_true]
    decide
  · simp only [hb, ite_false]
    decide

theorem lift_weight (k : ℕ) : rainbowWeight (liftColor (n := 4*k)) = 7*k := by
  let e : Fin k × Fin 4 ≃ Fin (4*k) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm k 4))
  have he (b : Fin k) (j : Fin 4) : (e (b,j)).val = 4*b.val+j.val := by
    change j.val + 4*b.val = _
    omega
  unfold rainbowWeight
  rw [Fintype.sum_prod_type]
  change (∑ r : Fin 4, ∑ j : Fin (4*k), (periodColor r (phase j.val)).card) = _
  have hs (r : Fin 4) :
      (∑ j : Fin (4*k), (periodColor r (phase j.val)).card) =
      ∑ b : Fin k, ∑ j : Fin 4, (periodColor r (phase (4*b.val+j.val))).card := by
    rw [← e.sum_comp (fun j => (periodColor r (phase j.val)).card), Fintype.sum_prod_type]
    simp only [he]
  simp_rw [hs]
  rw [Finset.sum_comm]
  simp_rw [block_weight]
  simp [Nat.mul_comm]

/-- Every positive odd block count supplies a singleton certificate below the proposed bound. -/
theorem odd_lift_counterexamples {k : ℕ} (hk : Odd k) :
    ∃ f : Vertex (4*k) → Finset (Fin 2), SingletonRainbow f ∧
      rainbowWeight f = 7*k ∧ rainbowWeight f < 8*k := by
  refine ⟨liftColor, lift_singletonRainbow hk, lift_weight k, ?_⟩
  rw [lift_weight]
  obtain ⟨a, ha⟩ := hk
  omega

#print axioms lift_singletonRainbow
#print axioms lift_weight
#print axioms odd_lift_counterexamples

end ZerovnikMobius

namespace ZerovnikMobius

/-- The lifted coloring yields simultaneous weight witnesses in all four models. -/
theorem odd_lift_four_bounds {k : ℕ} (hk : Odd k) :
    (∃ g : Vertex (4*k) → ℕ, Weak g ∧ ∑ v, g v = 7*k) ∧
    (∃ s : Finset (Vertex (4*k)), Ordinary s ∧ s.card = 7*k) ∧
    (∃ f : Vertex (4*k) → Finset (Fin 2), Rainbow f ∧ rainbowWeight f = 7*k) ∧
    (∃ f : Vertex (4*k) → Finset (Fin 2), SingletonRainbow f ∧ rainbowWeight f = 7*k) ∧
    7*k < 8*k := by
  obtain ⟨f,hf,hw,hl⟩ := odd_lift_counterexamples hk
  let s := Finset.univ.filter (fun v => f v ≠ ∅)
  have hi (v) : indicator s v = (f v).card := by
    by_cases h : f v = ∅
    · simp [indicator,s,h]
    · have hc := hf.2 v
      have hn : (f v).card ≠ 0 := fun he => h (Finset.card_eq_zero.mp he)
      simp [indicator,s,h,show (f v).card = 1 by omega]
  have hg := rainbow_to_weak f hf.1
  have hs : Ordinary s := by
    intro v hv
    have hzero : indicator s v = 0 := by simp [indicator,hv]
    rw [hi] at hzero
    have h := hg.2 v hzero
    simp_rw [← hi] at h
    simpa [indicator, Finset.filter_mem_eq_inter] using h
  refine ⟨⟨_,hg,hw⟩,⟨s,hs,?_⟩,⟨f,hf.1,hw⟩,⟨f,hf,hw⟩,?_⟩
  · rw [← indicator_weight]
    simp_rw [hi]
    exact hw
  · rwa [hw] at hl

#print axioms odd_lift_four_bounds

end ZerovnikMobius
