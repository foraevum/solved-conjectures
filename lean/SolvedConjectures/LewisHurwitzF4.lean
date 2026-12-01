import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Pell degrees for Duro's Question 4.17

This file proves the infinite arithmetic construction, including the exact
binomial trace of a double transposition on the indicated hook. The passage
from the witnesses to the full character table uses published core bounds
and the standard hook representation theorem, as detailed in the proof note.
-/

namespace DuroPell

/-- The size of a staircase with first row of length `r`. -/
def triangular (r : ℕ) : ℕ := (r + 1).choose 2

private theorem triangular_succ (r : ℕ) :
    triangular (r + 1) = triangular r + (r + 1) := by
  unfold triangular
  rw [Nat.choose_succ_succ' (r + 1) 1, Nat.choose_one_right, Nat.add_comm]

private theorem twice_choose_two (s : ℕ) : 2 * s.choose 2 + s = s ^ 2 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.choose_succ_succ' s 1, Nat.choose_one_right]
    nlinarith

private theorem twice_triangular (r : ℕ) : 2 * triangular r = r * (r + 1) := by
  have h := twice_choose_two (r + 1)
  unfold triangular
  nlinarith

private theorem triangular_strictMono : StrictMono triangular := by
  apply strictMono_nat_of_lt_succ
  intro r
  rw [triangular_succ]
  omega

/-- The Pell recurrence in coordinates `r=(u-1)/2` and `s`. -/
def parameters : ℕ → ℕ × ℕ
  | 0 => (12, 9)
  | i + 1 =>
    let (r, s) := parameters i
    (3*r + 4*s + 1, 2*r + 3*s + 1)

def degree (i : ℕ) : ℕ := (parameters i).2 ^ 2 + 1

/-- This is the signed trace on a coordinate exterior basis with two negative
eigenvalues in dimension `N`, for a hook of positive leg length `k`. -/
def hookTrace (N k : ℕ) : ℤ := (N.choose k : ℤ) - 4 * ((N - 2).choose (k - 1) : ℤ)

/-- Multiplication by `N(N-1)` clears the denominator in the normalized trace.
Writing `N=m+2` and `k=j+1` avoids boundary subtraction in the two recurrences. -/
private theorem binomial_ratio (m j : ℕ) :
    (m + 2) * (m + 1) * m.choose j =
      (j + 1) * (m + 1 - j) * (m + 2).choose (j + 1) := by
  have h₁ := Nat.add_one_mul_choose_eq m j
  have h₂ := Nat.choose_mul_succ_eq (m + 1) (j + 1)
  rw [show m + 1 + 1 - (j + 1) = m + 1 - j by omega] at h₂
  calc
    _ = (m + 2) * ((m + 1) * m.choose j) := by ring
    _ = (j + 1) * ((m + 1).choose (j + 1) * (m + 2)) := by rw [h₁]; ring
    _ = _ := by rw [h₂]; ring

/-- Every square dimension at least four has an explicit hook-trace zero. -/
theorem square_hook_zero (s : ℕ) (hs : 2 ≤ s) :
    0 < s.choose 2 ∧ s.choose 2 < s ^ 2 ∧ hookTrace (s ^ 2) (s.choose 2) = 0 := by
  let N := s ^ 2
  let k := s.choose 2
  have h : 2*k + s = N := twice_choose_two s
  have hk : 0 < k := Nat.choose_pos hs
  have hkN : k < N := by omega
  refine ⟨hk, hkN, ?_⟩
  let m := N - 2
  let j := k - 1
  have hm : m + 2 = N := by dsimp [m]; omega
  have hj : j + 1 = k := by dsimp [j]; omega
  have hrest : m + 1 - j + k = N := by omega
  have hsquare : s^2 = N := rfl
  have hprod : 4 * (j + 1) * (m + 1 - j) = (m + 2) * (m + 1) := by
    have hcompl : m + 1 - j = k + s := by omega
    rw [hj, hcompl]
    have hsq : (2*k+s)^2 = (m+2)^2 := congrArg (fun a : ℕ => a^2) (h.trans hm.symm)
    nlinarith only [hsq, hsquare, hm]
  have hr := binomial_ratio m j
  have heq : (m + 2) * (m + 1) * (4 * m.choose j) =
      (m + 2) * (m + 1) * (m + 2).choose (j + 1) := by
    calc
      _ = 4 * ((m + 2) * (m + 1) * m.choose j) := by ring
      _ = (4 * (j + 1) * (m + 1 - j)) * (m + 2).choose (j + 1) := by rw [hr]; ring
      _ = _ := by rw [hprod]
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (m + 2) * (m + 1)) heq
  rw [hm, hj] at he
  change (N.choose k : ℤ) - 4 * (m.choose j : ℤ) = 0
  exact sub_eq_zero.mpr (by exact_mod_cast he.symm)

private theorem parameter_invariant (i : ℕ) :
    let (r, s) := parameters i
    4 ≤ r ∧ 2 ≤ s ∧ r*(r+1) + 6 = 2*s^2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    simp only [parameters]
    rcases hp : parameters i with ⟨r,s⟩
    simp only [hp] at ih
    obtain ⟨hr,hs,heq⟩ := ih
    change 4 ≤ 3*r+4*s+1 ∧ 2 ≤ 2*r+3*s+1 ∧
      (3*r+4*s+1) * (3*r+4*s+1+1) + 6 = 2 * (2*r+3*s+1)^2
    exact ⟨by omega, by omega, by nlinarith⟩

theorem degree_strictMono : StrictMono degree := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold degree
  simp only [parameters]
  obtain ⟨r,s⟩ := parameters i
  dsimp
  exact Nat.add_lt_add_right (Nat.pow_lt_pow_left (by omega : s < 2*r+3*s+1) (by decide : 2 ≠ 0)) 1

/-- The witnesses used by the character-table argument. The norm is the
3-core criterion, the staircase bounds the number of 2-cycles, and the
two exclusions place the degree outside Duro's Corollary 4.16. -/
def Witness (n : ℕ) : Prop :=
  (∃ r s : ℕ, 4 ≤ r ∧ 2 ≤ s ∧ n = triangular r + 4 ∧ n = s^2 + 1) ∧
  (∃ x y : ℤ, 3 * (n : ℤ) + 1 = x^2 + x*y + y^2) ∧
  (∀ t : ℕ, n ≠ triangular t ∧ n - 2 ≠ triangular t) ∧
  (∃ k : ℕ, 0 < k ∧ k < n - 1 ∧ hookTrace (n - 1) k = 0)

/-- The arithmetic witness works at every square plus one four above a staircase. -/
theorem witness_of_shape (r s : ℕ) (hr : 4 ≤ r) (hs : 2 ≤ s)
    (ht : s^2 + 1 = triangular r + 4) : Witness (s^2 + 1) := by
  refine ⟨⟨r, s, hr, hs, ht, rfl⟩, ⟨(s:ℤ) - 2, (s:ℤ) + 2, ?_⟩, ?_, ?_⟩
  · push_cast
    ring
  · intro t
    by_cases htr : t ≤ r
    · have hle := triangular_strictMono.monotone htr
      dsimp
      omega
    · have hle := triangular_strictMono.monotone (show r + 1 ≤ t by omega)
      rw [triangular_succ] at hle
      dsimp
      omega
  · simpa using (show ∃ k : ℕ, 0 < k ∧ k < s^2 ∧ hookTrace (s^2) k = 0 from
      ⟨s.choose 2, square_hook_zero s hs⟩)

theorem degree_witness (i : ℕ) : Witness (degree i) := by
  have hi := parameter_invariant i
  unfold degree
  rcases hp : parameters i with ⟨r,s⟩
  simp only [hp] at hi
  obtain ⟨hr,hs,heq⟩ := hi
  apply witness_of_shape r s hr hs
  nlinarith [twice_triangular r]

/-- Unconditionally, infinitely many distinct degrees have all four witnesses. -/
theorem infinitely_many_degrees : {n : ℕ | Witness n}.Infinite := by
  apply (Set.infinite_range_of_injective degree_strictMono.injective).mono
  rintro n ⟨i, rfl⟩
  exact degree_witness i

#print axioms square_hook_zero
#print axioms degree_strictMono
#print axioms witness_of_shape
#print axioms degree_witness
#print axioms infinitely_many_degrees

end DuroPell
