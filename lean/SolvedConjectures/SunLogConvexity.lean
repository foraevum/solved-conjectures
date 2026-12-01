module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Strict log-convexity of real powers of the rising binomial coefficients. -/

public section

namespace SunLogConvexity

open Finset

/-- The weighted sum of real powers of rising binomial coefficients. -/
noncomputable def row (m q : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), ((n + k).choose k : ℝ) ^ m * q ^ k

private noncomputable def factor (n i : ℕ) : ℝ :=
  2 * ((n : ℝ) - i) / (2 * n - i)

private noncomputable def segment (n j : ℕ) : ℝ :=
  ∏ i ∈ range j, factor n i

private noncomputable def normalized (m t : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), t ^ j * segment n j ^ m

private noncomputable def central (n : ℕ) : ℝ := n.centralBinom

private lemma central_pos (n : ℕ) : 0 < central n := by
  unfold central
  exact_mod_cast Nat.centralBinom_pos n

private lemma factor_bounds {n i : ℕ} (hi : i ≤ n) :
    0 ≤ factor n i ∧ factor n i ≤ 1 := by
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  have hn : 0 ≤ (n : ℝ) := by positivity
  have h₀ : 0 ≤ (i : ℝ) := by positivity
  unfold factor
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · rcases eq_or_lt_of_le hn with h | h
    · have : (i : ℝ) = 0 := by linarith
      rw [← h, this]
      norm_num
    · apply (div_le_iff₀ (by linarith : 0 < 2 * (n : ℝ) - i)).2
      linarith

private lemma factor_zero (n : ℕ) : factor n n = 0 := by simp [factor]

private lemma factor_increment {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) :
    factor n i ≤ factor (n + 1) i ∧
      factor (n + 1) i - factor n i ≤ 2 * i / ((n : ℝ) * (n + 2)) := by
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  have h₀ : 0 ≤ (i : ℝ) := by positivity
  have ha : 0 < 2 * (n : ℝ) - i := by linarith
  have hb : 0 < 2 * ((n : ℝ) + 1) - i := by linarith
  have hc : 0 < (n : ℝ) * (n + 2) := by positivity
  have hden : (n : ℝ) * (n + 2) ≤ (2 * n - i) * (2 * (n + 1) - i) := by
    apply mul_le_mul <;> linarith
  have heq : factor (n + 1) i - factor n i =
      2 * i / ((2 * (n : ℝ) - i) * (2 * (n + 1) - i)) := by
    unfold factor
    push_cast
    field_simp
    ring
  constructor
  · apply sub_nonneg.mp
    rw [heq]
    positivity
  · rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) hc hden

private lemma segment_succ (n j : ℕ) :
    segment n (j + 1) = segment n j * factor n j :=
  prod_range_succ _ _

private lemma segment_bounds {n j : ℕ} (hj : j ≤ n + 1) :
    0 ≤ segment n j ∧ segment n j ≤ 1 := by
  induction j with
  | zero => simp [segment]
  | succ j ih =>
    obtain ⟨ha, hb⟩ := ih (by omega)
    obtain ⟨hc, hd⟩ := factor_bounds (n := n) (i := j) (by omega)
    rw [segment_succ]
    exact ⟨mul_nonneg ha hc, (mul_le_mul_of_nonneg_right hb hc).trans (by simpa using hd)⟩

private lemma segment_mono {n j : ℕ} (hj : j ≤ n + 1) :
    segment n j ≤ segment (n + 1) j := by
  induction j with
  | zero => simp [segment]
  | succ j ih =>
    have h : j ≤ n := by omega
    have hf : factor n j ≤ factor (n + 1) j := by
      by_cases hn : n = 0
      · subst n
        have : j = 0 := by omega
        subst j
        norm_num [factor]
      · exact (factor_increment (by omega) h).1
    rw [segment_succ, segment_succ]
    exact mul_le_mul (ih (by omega)) hf (factor_bounds h).1 (segment_bounds (by omega)).1

private lemma segment_increment {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n + 1) :
    segment (n + 1) j - segment n j ≤ (j : ℝ) * (j - 1) / ((n : ℝ) * (n + 2)) := by
  induction j with
  | zero => simp [segment]
  | succ j ih =>
    have h : j ≤ n := by omega
    have h' : j ≤ n + 1 := by omega
    obtain ⟨hf, hdiff⟩ := factor_increment hn h
    have ha := (segment_bounds h').2
    have hb := (factor_bounds (n := n + 1) (i := j) (by omega)).2
    have h₁ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (segment_mono h'))
    have h₂ := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hf)
    rw [segment_succ, segment_succ]
    push_cast
    calc
      _ ≤ (segment (n + 1) j - segment n j) + (factor (n + 1) j - factor n j) := by nlinarith
      _ ≤ _ := (add_le_add (ih h') hdiff).trans_eq (by rw [← add_div]; ring)

private lemma rpow_increment {x y m : ℝ} (hm : 2 ≤ m) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) : y ^ m - x ^ m ≤ m * (y - x) := by
  rcases eq_or_lt_of_le (hx.trans hxy) with h | hypos
  · have hx0 : x = 0 := by linarith
    simp [← h, hx0]
  have hratio : 0 ≤ x / y := div_nonneg hx hypos.le
  have hratio' : x / y ≤ 1 := (div_le_one hypos).2 hxy
  have hbern := one_add_mul_self_le_rpow_one_add (show -1 ≤ x / y - 1 by linarith)
    (show 1 ≤ m by linarith)
  rw [show 1 + (x / y - 1) = x / y by ring, Real.div_rpow hx hypos.le] at hbern
  have hscaled := (le_div_iff₀ (Real.rpow_pos_of_pos hypos m)).mp hbern
  have hbound := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one hypos.le hy
    (show 1 ≤ m by linarith)) (mul_nonneg (show 0 ≤ m by linarith) (sub_nonneg.mpr hratio'))
  have hcancel := congrArg (fun z : ℝ => m * z) (div_mul_cancel₀ x hypos.ne')
  nlinarith only [hscaled, hbound, hcancel]

/-- Exact remainder in the differentiated geometric sum at one quarter. -/
private noncomputable def tailPolynomial (x : ℝ) := 4 / 3 * x ^ 2 - 4 / 9 * x + 8 / 27

private lemma geometric_bound (N : ℕ) :
    ∑ j ∈ range N, (1 / 4 : ℝ) ^ j * ((j : ℝ) * (j - 1)) ≤ 8 / 27 := by
  have eqn : ∑ j ∈ range N, (1 / 4 : ℝ) ^ j * ((j : ℝ) * (j - 1)) =
      8 / 27 - (1 / 4 : ℝ) ^ N * tailPolynomial N := by
    induction N with
    | zero => norm_num [tailPolynomial]
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ]
      push_cast
      unfold tailPolynomial
      ring
  rw [eqn]
  have hp : 0 ≤ tailPolynomial N := by
    unfold tailPolynomial
    nlinarith [sq_nonneg ((N : ℝ) - 1 / 6)]
  linarith [mul_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) ^ N) hp]

private lemma normalized_one_le {m t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 1 ≤ normalized m t n := by
  have hpos (j : ℕ) (hj : j ∈ range (n + 1)) : 0 ≤ t ^ j * segment n j ^ m :=
    mul_nonneg (pow_nonneg ht _) (Real.rpow_nonneg (segment_bounds (mem_range.mp hj).le).1 _)
  simpa [normalized, segment] using single_le_sum hpos (show 0 ∈ range (n + 1) by simp)

private lemma normalized_mono {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (n : ℕ) :
    normalized m t n ≤ normalized m t (n + 1) := by
  unfold normalized
  rw [sum_range_succ (n := n + 1)]
  refine le_trans ?_ (le_add_of_nonneg_right ?_)
  · apply sum_le_sum
    intro j hj
    have h := (mem_range.mp hj).le
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (segment_bounds h).1 (segment_mono h) hm)
      (pow_nonneg ht _)
  · exact mul_nonneg (pow_nonneg ht _) (Real.rpow_nonneg (segment_bounds (by omega)).1 _)

private lemma normalized_increment {m t : ℝ} (hm : 2 ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 1 / 4)
    {n : ℕ} (hn : 1 ≤ n) :
    normalized m t (n + 1) - normalized m t n ≤ (8 / 27) * (m / ((n : ℝ) * (n + 2))) := by
  let d := (n : ℝ) * (n + 2)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 0 < d := by dsimp [d]; positivity
  have hzero : segment n (n + 1) = 0 := by rw [segment_succ, factor_zero, mul_zero]
  have extend : normalized m t n = ∑ j ∈ range (n + 2), t ^ j * segment n j ^ m := by
    rw [sum_range_succ, hzero, Real.zero_rpow (by linarith : m ≠ 0), mul_zero, add_zero]
    rfl
  rw [extend, normalized, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range (n + 2), ((1 / 4 : ℝ) ^ j * ((j : ℝ) * (j - 1))) * (m / d) := by
      apply sum_le_sum
      intro j hj
      have hj' : j ≤ n + 1 := by simp at hj; omega
      have ha := (segment_bounds hj').1
      have hb := (segment_bounds (n := n + 1) (j := j) (by omega)).2
      have hpow := rpow_increment hm ha (segment_mono hj') hb
      have hdiff := segment_increment hn hj'
      have hj₀ : 0 ≤ (j : ℝ) * (j - 1) := by
        cases j with
        | zero => simp
        | succ k => push_cast; nlinarith [sq_nonneg (k : ℝ)]
      rw [← mul_sub]
      calc
        _ ≤ t ^ j * (m * ((j : ℝ) * (j - 1) / d)) :=
          mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left hdiff (by linarith)))
            (pow_nonneg ht _)
        _ ≤ (1 / 4 : ℝ) ^ j * (m * ((j : ℝ) * (j - 1) / d)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht ht' _)
            (mul_nonneg (by linarith) (div_nonneg hj₀ hd.le))
        _ = _ := by ring
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (geometric_bound _) (div_nonneg (by linarith) hd.le)

/-- The binomial coefficient in column n-j of a row, normalized with powers of two. -/
private lemma segment_binomial (n j : ℕ) (hj : j ≤ n) :
    central n * segment n j = (2 : ℝ) ^ j * ((n + (n - j)).choose (n - j) : ℝ) := by
  induction j with
  | zero => simp [segment, central, Nat.centralBinom, two_mul]
  | succ j ih =>
    let k := n - (j + 1)
    have hkj : n - j = k + 1 := by dsimp [k]; omega
    have hk : (k : ℝ) + 1 = n - j := by
      rw [← Nat.cast_sub (by omega : j ≤ n), hkj, Nat.cast_add, Nat.cast_one]
    have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq (n + k) k)
    push_cast at hc
    rw [segment_succ, ← mul_assoc, ih (by omega), hkj]
    change 2 ^ j * (↑((n + (k + 1)).choose (k + 1)) : ℝ) * factor n j =
      2 ^ (j + 1) * ↑((n + k).choose k)
    rw [← Nat.add_assoc n k 1, pow_succ]
    unfold factor
    have hden : 0 < 2 * (n : ℝ) - j := by
      have h : (j : ℝ) < n := by exact_mod_cast (show j < n by omega)
      linarith
    rw [← hk, show 2 * (n : ℝ) - j = n + k + 1 by linarith]
    field_simp
    linear_combination -hc

private lemma row_factorization (m q : ℝ) (hq : 0 < q) (n : ℕ) :
    row m q n = (q ^ n * central n ^ m) * normalized m ((2 ^ m * q)⁻¹) n := by
  unfold row normalized
  rw [← sum_range_reflect (fun k : ℕ => ((n + k).choose k : ℝ) ^ m * q ^ k) (n + 1), mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa using mem_range.mp hj
  simp only [Nat.add_sub_cancel]
  have h := congrArg (fun x : ℝ => x ^ m) (segment_binomial n j hj')
  rw [Real.mul_rpow (central_pos n).le (segment_bounds (by omega)).1,
    Real.mul_rpow (by positivity) (by positivity)] at h
  have pcomm : ((2 : ℝ) ^ j) ^ m = ((2 : ℝ) ^ m) ^ j := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
  rw [pcomm] at h
  have hqpow : q ^ n = q ^ (n - j) * q ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
  have hcoeff : (((n + (n - j)).choose (n - j) : ℝ) ^ m) =
      central n ^ m * segment n j ^ m / ((2 : ℝ) ^ m) ^ j := by
    apply (eq_div_iff (by positivity)).2
    linarith only [h]
  rw [hcoeff, hqpow, inv_pow, mul_pow]
  field_simp

private lemma central_step (n : ℕ) : ((n : ℝ) + 1) * central (n + 1) =
    2 * (2 * (n : ℝ) + 1) * central n := by
  unfold central
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

private lemma central_curvature (n : ℕ) :
    central n * central (n + 2) =
      central (n + 1) ^ 2 * (1 + 1 / (((n : ℝ) + 2) * (2 * n + 1))) := by
  have ha : central n = ((n : ℝ) + 1) * central (n + 1) / (2 * (2 * (n : ℝ) + 1)) := by
    apply (eq_div_iff (by positivity)).2
    linarith only [central_step n]
  have hb : central (n + 2) =
      2 * (2 * ((n : ℝ) + 1) + 1) * central (n + 1) / ((n : ℝ) + 2) := by
    apply (eq_div_iff (by positivity)).2
    have h := central_step (n + 1)
    push_cast at h
    linarith only [h]
  rw [ha, hb]
  field_simp [show 2 * (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]
  ring

private lemma normalized_step {m t : ℝ} (hm : 2 ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 1 / 4)
    (n : ℕ) : normalized m t (n + 1) <
      (1 + 1 / (((n : ℝ) + 2) * (2 * n + 1))) ^ m * normalized m t n := by
  let x := 1 / (((n : ℝ) + 2) * (2 * n + 1))
  have hx : 0 < x := by dsimp [x]; positivity
  have hinc : normalized m t (n + 1) - normalized m t n < m * x := by
    cases n with
    | zero =>
      norm_num [normalized, segment, factor, sum_range_succ, prod_range_succ, x]
      linarith
    | succ k =>
      have h := normalized_increment hm ht ht' (n := k + 1) (by omega)
      apply h.trans_lt
      dsimp [x]
      push_cast
      have h₁ : 0 < ((k : ℝ) + 1) * (k + 1 + 2) := by positivity
      have h₂ : 0 < ((k : ℝ) + 1 + 2) * (2 * (k + 1) + 1) := by positivity
      rw [← mul_div_assoc, mul_one_div, div_lt_div_iff₀ h₁ h₂]
      nlinarith [mul_nonneg (by linarith : 0 ≤ m) (sq_nonneg (k : ℝ)),
        mul_nonneg (by linarith : 0 ≤ m) (by positivity : 0 ≤ (k : ℝ))]
  have hnorm := normalized_one_le (m := m) ht n
  have hmul := mul_le_mul_of_nonneg_left hnorm (mul_nonneg (by linarith : 0 ≤ m) hx.le)
  have hbern := one_add_mul_self_le_rpow_one_add (show -1 ≤ x by linarith) (show 1 ≤ m by linarith)
  calc
    _ < (1 + m * x) * normalized m t n := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hbern (by linarith)

/-- Strict log-convexity at every positive center for q ≥ 2^(2-m), m ≥ 2. -/
theorem weighted_strict_log_convex {m q : ℝ} (hm : 2 ≤ m) (hq : (2 : ℝ) ^ (2 - m) ≤ q)
    (n : ℕ) : row m q (n + 1) ^ 2 < row m q n * row m q (n + 2) := by
  have hbase : 0 < (2 : ℝ) ^ m := by positivity
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  let t := ((2 : ℝ) ^ m * q)⁻¹
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hquarter : t ≤ 1 / 4 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)] at hq
    norm_num at hq
    dsimp [t]
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [(div_le_iff₀ hbase).mp hq]
  let r := 1 + 1 / (((n : ℝ) + 2) * (2 * n + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hstep : normalized m t (n + 1) < r ^ m * normalized m t n :=
    normalized_step hm ht hquarter n
  have hmono := normalized_mono (m := m) (by linarith) ht (n + 1)
  have hpos := lt_of_lt_of_le zero_lt_one (normalized_one_le (m := m) ht (n + 1))
  have hnormalized : normalized m t (n + 1) ^ 2 <
      r ^ m * normalized m t n * normalized m t (n + 2) := by
    rw [pow_two]
    exact (mul_lt_mul_of_pos_right hstep hpos).trans_le
      (mul_le_mul_of_nonneg_left hmono (by linarith))
  have hc := congrArg (fun z : ℝ => z ^ m) (central_curvature n)
  change (central n * central (n + 2)) ^ m = (central (n + 1) ^ 2 * r) ^ m at hc
  rw [Real.mul_rpow (central_pos n).le (central_pos _).le,
    Real.mul_rpow (sq_nonneg _) hr.le] at hc
  have hcomm : (central (n + 1) ^ 2) ^ m = (central (n + 1) ^ m) ^ 2 := by
    rw [← Real.rpow_natCast_mul (central_pos _).le, mul_comm,
      Real.rpow_mul_natCast (central_pos _).le]
  rw [hcomm] at hc
  simp only [row_factorization m q hq']
  change (q ^ (n + 1) * central (n + 1) ^ m * normalized m t (n + 1)) ^ 2 <
    q ^ n * central n ^ m * normalized m t n *
      (q ^ (n + 2) * central (n + 2) ^ m * normalized m t (n + 2))
  have H := mul_lt_mul_of_pos_left hnormalized
    (show 0 < (q ^ (n + 1)) ^ 2 * (central (n + 1) ^ m) ^ 2 by
      have := central_pos (n + 1)
      positivity)
  calc
    _ = ((q ^ (n + 1)) ^ 2 * (central (n + 1) ^ m) ^ 2) * normalized m t (n + 1) ^ 2 := by ring
    _ < _ := H
    _ = (q ^ (n + 1)) ^ 2 * (central n ^ m * central (n + 2) ^ m) *
          normalized m t n * normalized m t (n + 2) := by rw [hc]; ring
    _ = _ := by simp only [pow_succ]; ring

/-- Sun's scalar sequence at weight one, for every real exponent m ≥ 2. -/
theorem scalar_strict_log_convex {m : ℝ} (hm : 2 ≤ m) (n : ℕ) :
    (∑ k ∈ range (n + 2), (((n + 1) + k).choose k : ℝ) ^ m) ^ 2 <
      (∑ k ∈ range (n + 1), ((n + k).choose k : ℝ) ^ m) *
      (∑ k ∈ range (n + 3), (((n + 2) + k).choose k : ℝ) ^ m) := by
  have hq : (2 : ℝ) ^ (2 - m) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  simpa [row] using weighted_strict_log_convex hm hq n

#print axioms weighted_strict_log_convex
#print axioms scalar_strict_log_convex

end SunLogConvexity
