import Mathlib

/-! Magic positivity for dilations of the rank-three hypersimplex on ten coordinates.
The lattice count uses the box constraints and the defining coordinate sum. -/

noncomputable section

namespace HypersimplexMagic

open Finset
open scoped BigOperators PowerSeries

/-- Integer points in the dilate of the cube slice with coordinate sum `r`. -/
def latticeCount (r n t : ℕ) : ℕ :=
  (univ.filter fun v : Fin n → Fin (t + 1) => ∑ i, (v i).val = r * t).card

/-- A nonnegative expansion of the Ehrhart counting function in the degree
`n - 1` magic basis. For the nondegenerate hypersimplices this is their dimension. -/
def MagicAt (r n s : ℕ) : Prop :=
  ∃ b : Fin n → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ t : ℕ,
    (latticeCount r n (s * t) : ℝ) =
      ∑ i, b i * (t : ℝ) ^ i.val * (t + 1 : ℝ) ^ (n - 1 - i.val)

/-- The least strictly positive dilation with a magic-positive Ehrhart polynomial. -/
def HasMagicIndex (r n s : ℕ) : Prop :=
  IsLeast {k : ℕ | 0 < k ∧ MagicAt r n k} s

/-- The universal equality asked in Question 5.9 of arXiv:2504.21395v1. -/
def Question59 : Prop :=
  ∀ n k : ℕ, k + 2 ≤ n / 2 → HasMagicIndex (n / 2 - k) n (k + 2)

private abbrev Series := PowerSeries ℝ

private def box (t : ℕ) : Series :=
  ∑ i : Fin (t + 1), PowerSeries.X ^ i.val

private lemma count_as_coeff (r n t : ℕ) :
    (latticeCount r n t : ℝ) = PowerSeries.coeff (r*t) (box t ^ n) := by
  classical
  unfold box
  rw [Fintype.sum_pow, map_sum]
  simp_rw [Finset.prod_pow_eq_pow_sum, PowerSeries.coeff_X_pow]
  simp [latticeCount, eq_comm]

private def den : Series := PowerSeries.mk fun m => ((9 + m).choose 9 : ℝ)

private lemma box_power (t : ℕ) :
    box t ^ 10 = (1 - PowerSeries.X ^ (t+1)) ^ 10 * den := by
  let g : Series := PowerSeries.mk 1
  have hg : g * (1 - PowerSeries.X) = 1 := PowerSeries.mk_one_mul_one_sub_eq_one ℝ
  have hbox : box t * (1 - PowerSeries.X) = 1 - PowerSeries.X ^ (t+1) := by
    simpa [box, Fin.sum_univ_eq_sum_range] using
      (geom_sum_mul_neg (PowerSeries.X : Series) (t+1))
  have h : box t = (1 - PowerSeries.X ^ (t+1)) * g := by
    rw [← hbox, mul_assoc, mul_comm (1 - PowerSeries.X), hg, mul_one]
  rw [h, mul_pow]
  exact congrArg _ (PowerSeries.mk_one_pow_eq_mk_choose_add ℝ 9)

private def tailFactor (z : Series) : Series :=
  -120 + 210*z - 252*z^2 + 210*z^3 - 120*z^4 + 45*z^5 - 10*z^6 + z^7

private lemma numerator (z v : Series) :
    (1-z)^10*v = v - 10 • (z*v) + 45 • (z^2*v) + z^3*(tailFactor z*v) := by
  simp only [tailFactor, nsmul_eq_mul]
  ring

theorem lattice_count_three_ten (t : ℕ) :
    (latticeCount 3 10 t : ℝ) =
      ((3*t+9).choose 9 : ℝ) - 10*((2*t+8).choose 9 : ℝ) +
        45*((t+7).choose 9 : ℝ) := by
  rw [count_as_coeff, box_power, numerator]
  simp only [map_add, map_sub, map_nsmul]
  simp only [nsmul_eq_mul, ← pow_mul,
    PowerSeries.coeff_X_pow_mul', den, PowerSeries.coeff_mk]
  simp only [show ¬ (t+1)*3 ≤ 3*t by omega, ite_false, add_zero]
  by_cases h : 2 ≤ t
  · simp only [show t+1 ≤ 3*t by omega, show (t+1)*2 ≤ 3*t by omega, ite_true]
    rw [show 9 + 3*t = 3*t+9 by omega, show 9+(3*t-(t+1))=2*t+8 by omega,
      show 9+(3*t-(t+1)*2)=t+7 by omega]
    norm_num
  · interval_cases t <;> norm_num [Nat.choose]

#print axioms lattice_count_three_ten

/-- Numerators of the magic coefficients at dilation three, with denominator 9!. -/
private def weights : Fin 10 → ℝ :=
  ![362880,2873664,16234128,47753712,84146796,91046052,39207888,5549904,354240,0]

theorem magic_at_three : MagicAt 3 10 3 := by
  refine ⟨fun i => weights i / 362880, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [weights]
  · intro t
    rw [lattice_count_three_ten]
    simp only [Nat.cast_choose_eq_descPochhammer_div ℝ]
    norm_num [descPochhammer_succ_eval, Nat.factorial, weights, Fin.sum_univ_succ,
      Nat.cast_add, Nat.cast_mul]
    ring

#print axioms magic_at_three

/-- Evaluations at zero and one already rule out the original dilation. -/
private lemma not_magic_one : ¬ MagicAt 3 10 1 := by
  rintro ⟨b, hb, h⟩
  have h0 := h 0
  have h1 := h 1
  norm_num [lattice_count_three_ten, Fin.sum_univ_succ, Nat.choose] at h0 h1
  linarith [hb 1, hb 2, hb 3, hb 4, hb 5, hb 6, hb 7, hb 8, hb 9]

/-- Evaluate at ten consecutive integers and extract the fifth basis coefficient.
The integer weights are a row of the inverse evaluation matrix, scaled by 120960. -/
private lemma not_magic_two : ¬ MagicAt 3 10 2 := by
  rintro ⟨b, hb, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  simp only [lattice_count_three_ten, Nat.cast_choose_eq_descPochhammer_div ℝ] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  norm_num [descPochhammer_succ_eval, Nat.factorial, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have negCoeff : 120960 * b 5 = -5504 := by
    linear_combination 56964266 * h0 - 172182147 * h1 + 408428568 * h2 -
      676222932 * h3 + 785711388 * h4 - 641091906 * h5 + 360931032 * h6 -
      133862388 * h7 + 29494602 * h8 - 2929523 * h9
  linarith [hb 5]

theorem index_three_ten : HasMagicIndex 3 10 3 := by
  refine ⟨⟨by decide, magic_at_three⟩, ?_⟩
  rintro s ⟨hs, hmagic⟩
  by_contra! hlt
  interval_cases s
  · exact not_magic_one hmagic
  · exact not_magic_two hmagic

#print axioms index_three_ten

theorem question_5_9_false : ¬ Question59 := by
  intro h
  have claim : HasMagicIndex 3 10 4 := h 10 2 (by decide)
  have bad : 4 ≤ 3 := claim.2 ⟨by decide, magic_at_three⟩
  omega

#print axioms question_5_9_false

end HypersimplexMagic
