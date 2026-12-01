import Mathlib

/-!
# Positivity for fixed-column partition hooks

The integer formal power series in Conjecture 1 of INTEGERS 25 (2025), A28,
has positive coefficients exactly from degree m - 1 onward. Removing the
initial factor q^k from the hook term yields a stronger inequality with
threshold 2(m - 1) + (k - 1). The product convention is implemented by
partition generating functions, and all identities hold in the kernel.
-/

namespace ColumnHooks

open scoped BigOperators
open Finset

abbrev Series := PowerSeries ℤ
noncomputable abbrev q : Series := PowerSeries.X

noncomputable def poch (a : Series) (i : ℕ) : Series :=
  ∏ j ∈ Finset.range i, (1 - a * q ^ j)

noncomputable def gauss : ℕ → ℕ → Series
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | h + 1, i + 1 => q ^ (i + 1) * gauss h (i + 1) + gauss h i

theorem poch_succ (a : Series) (i : ℕ) :
    poch a (i+1) = poch a i * (1-a*q^i) := by
  simp [poch, Finset.prod_range_succ]

private theorem gauss_out (h i : ℕ) (hi : h < i) : gauss h i = 0 := by
  induction h generalizing i with
  | zero => cases i <;> simp_all [gauss]
  | succ h ih =>
    cases i with
    | zero => omega
    | succ i => simp [gauss, ih i (by omega), ih (i+1) (by omega)]

private theorem gauss_top (h : ℕ) : gauss h h = 1 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [gauss, gauss_out h (h+1) (by omega), ih]

private theorem gauss_left (h : ℕ) : gauss h 0 = 1 := by cases h <;> rfl

theorem gauss_nonneg (h i n : ℕ) : 0 ≤ PowerSeries.coeff n (gauss h i) := by
  induction h generalizing i n with
  | zero =>
    cases i with
    | zero => rw [gauss, PowerSeries.coeff_one]; split <;> decide
    | succ i => simp [gauss]
  | succ h ih =>
    cases i with
    | zero => rw [gauss, PowerSeries.coeff_one]; split <;> decide
    | succ i =>
      rw [gauss, map_add]
      apply add_nonneg _ (ih i n)
      rw [show q = PowerSeries.X by rfl, PowerSeries.coeff_X_pow_mul']
      split <;> first | apply ih | exact le_rfl

theorem gauss_factorial {h i : ℕ} (hi : i ≤ h) :
    gauss h i * poch q i * poch q (h-i) = poch q h := by
  induction h generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [gauss, poch]
  | succ h ih =>
    cases i with
    | zero => simp [gauss_left, poch]
    | succ i =>
      by_cases top : i = h
      · subst i
        simp [gauss_top, poch]
      have h1 : i+1 ≤ h := by omega
      have h2 : i ≤ h := by omega
      have he : h-i = (h-(i+1))+1 := by omega
      have e1 := ih h1
      have e2 := ih h2
      rw [gauss, Nat.succ_sub_succ_eq_sub, poch_succ q h]
      calc
        _ = (gauss h (i+1) * poch q (i+1) * poch q (h-(i+1))) *
            (q^(i+1) * (1-q*q^(h-(i+1)))) +
            (gauss h i * poch q i * poch q (h-i)) * (1-q*q^i) := by
              rw [he, poch_succ q (h-(i+1)), poch_succ q i]
              ring
        _ = _ := by
          rw [e1,e2]
          have ep : q^(i+1) * q^(h-(i+1)) = q^h := by
            rw [← pow_add]
            congr 1
            omega
          linear_combination -poch q h * q * ep +
            poch q h * (pow_succ' q i)

theorem finite_partition_of_unity (h : ℕ) (x : Series) :
    ∑ i ∈ Finset.range (h+1), gauss h i * x^(h-i) * poch x i = 1 := by
  induction h with
  | zero => simp [gauss, poch]
  | succ h ih =>
    let U := fun i => q^i * gauss h i * x^(h+1-i) * poch x i
    let V := fun i => gauss h i * x^(h-i) * poch x (i+1)
    have term (i : ℕ) :
        gauss (h+1) (i+1) * x^(h+1-(i+1)) * poch x (i+1) = U (i+1) + V i := by
      simp only [U,V,gauss,Nat.succ_sub_succ_eq_sub]
      ring
    have bot : gauss (h+1) 0 * x^(h+1-0) * poch x 0 = U 0 := by
      simp [U,gauss_left]
    have top : U (h+1) = 0 := by simp [U, gauss_out h (h+1) (by omega)]
    rw [Finset.sum_range_succ',bot]
    simp_rw [term]
    rw [Finset.sum_add_distrib]
    calc
      _ = (∑ i ∈ range ((h+1)+1), U i) + ∑ i ∈ range (h+1), V i := by
        rw [Finset.sum_range_succ' U]
        ring
      _ = ∑ i ∈ range (h+1), (U i + V i) := by
        rw [Finset.sum_range_succ U, top, add_zero, Finset.sum_add_distrib]
      _ = _ := by
        rw [← ih]
        apply Finset.sum_congr rfl
        intro i hi
        have hle : i ≤ h := by simpa using hi
        have ee : h+1-i = (h-i)+1 := by omega
        simp only [U, V, ee, pow_succ x, poch_succ]
        ring

end ColumnHooks

/-! ## Generating functions for allowed part sizes -/

namespace ColumnHooks

open scoped PowerSeries.WithPiTopology

/-- Counts partitions all of whose parts satisfy the predicate. -/
noncomputable def euler (P : ℕ → Prop) [DecidablePred P] : Series :=
  PowerSeries.mk fun n => ((Nat.Partition.restricted n P).card : ℤ)

/-- The Euler factor counting partitions into parts of the single size d. -/
noncomputable def geom (d : ℕ) : Series := euler (· = d)

noncomputable def part : Series := euler (fun _ => True)

/-- The Euler product over all part sizes at least k. -/
noncomputable def tail (k : ℕ) : Series := euler (k ≤ ·)

private theorem geom_tsum {d : ℕ} (hd : 0 < d) : geom d = ∑' j : ℕ, (q^d)^j := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [geom,euler,Nat.Partition.powerSeriesMk_card_restricted_eq_tprod]
  rw [← (hasProd_ite_eq t (∑' j : ℕ, (q^(t+1))^j)).tprod_eq]
  apply tprod_congr
  intro b
  by_cases hb : b = t
  · subst b
    simp [pow_mul]
  · simp [hb]

theorem geom_cancel {d : ℕ} (hd : 0 < d) : geom d * (1-q^d) = 1 := by
  rw [geom_tsum hd]
  exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by
    simp [hd.ne'])

theorem geom_nonneg {d : ℕ} (_hd : 0 < d) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (geom d) := by simp [geom,euler]

private theorem euler_split (P Q R : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (unionPQ : ∀ d, 0 < d → (R d ↔ P d ∨ Q d))
    (disj : ∀ d, 0 < d → P d → ¬ Q d) : euler P * euler Q = euler R := by
  simp only [euler, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod]
  rw [← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ P).tprod_mul
    (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ Q)]
  apply tprod_congr
  intro b
  by_cases hP : P (b+1) <;> by_cases hQ : Q (b+1) <;>
    simp_all [unionPQ (b+1) (by omega), disj (b+1) (by omega)]

private theorem euler_poch {s : ℕ} (hs : 0 < s) (i : ℕ) :
    part * poch (q^s) i = euler (fun d => d < s ∨ s+i ≤ d) := by
  induction i with
  | zero =>
    simp only [poch, Finset.range_zero, Finset.prod_empty, mul_one, Nat.add_zero]
    apply PowerSeries.ext
    intro n
    simp [part,euler, Nat.Partition.restricted, lt_or_ge]
  | succ i ih =>
    have split := euler_split (fun d => d < s ∨ s+(i+1) ≤ d) (· = s+i)
      (fun d => d < s ∨ s+i ≤ d) (by intros; omega) (by intros; omega)
    change euler _ * geom (s+i) = _ at split
    rw [poch_succ, ← mul_assoc, ih, ← split, ← pow_add, mul_assoc, geom_cancel (by omega),
      mul_one]

theorem part_poch_tail (h : ℕ) : part * poch q h = tail (h+1) := by
  have E := euler_poch (s := 1) (by decide) h
  rw [pow_one] at E
  rw [E]
  apply PowerSeries.ext
  intro n
  simp only [tail,euler,PowerSeries.coeff_mk, Nat.Partition.restricted]
  congr 2
  apply Finset.filter_congr
  intro pt _
  constructor <;> intro H d hd
  · have := H d hd
    have := pt.parts_pos hd
    omega
  · right
    simpa [Nat.add_comm] using H d hd

theorem part_poch_nonneg {s : ℕ} (hs : 0 < s) (i n : ℕ) :
    0 ≤ PowerSeries.coeff n (part * poch (q^s) i) := by
  rw [euler_poch hs]
  simp [euler]

theorem part_cancel_pos {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    0 < PowerSeries.coeff n (part * (1-q^k)) := by
  have E := euler_poch (s := k) (by omega) 1
  simp only [poch, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    pow_zero, mul_one] at E
  rw [E]
  simp only [euler, PowerSeries.coeff_mk, Nat.cast_pos, Finset.card_pos]
  refine ⟨Nat.Partition.ofSums n (Multiset.replicate n 1) (by simp), ?_⟩
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  intro d hd
  rw [Nat.Partition.ofSums_parts] at hd
  have rep := (Multiset.mem_filter.mp hd).1
  have : d = 1 := (Multiset.eq_of_mem_replicate rep)
  omega

end ColumnHooks

/-! ## Coefficients of the published difference -/

namespace ColumnHooks

open Finset
open PowerSeries (coeff)

noncomputable section

private def NonnegCoeffs (f : Series) : Prop := ∀ n, 0 ≤ coeff n f

private theorem nn_add {f g : Series} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) :
    NonnegCoeffs (f+g) := fun n => by rw [map_add]; exact add_nonneg (hf n) (hg n)

private theorem nn_mul {f g : Series} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) :
    NonnegCoeffs (f*g) := fun n => by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun z _ => mul_nonneg (hf z.1) (hg z.2)

private theorem nn_qpow (d : ℕ) : NonnegCoeffs (q^d) := fun n => by
  simp only [q, PowerSeries.coeff_X_pow]
  split <;> decide

private theorem nn_sum {ι : Type*} (t : Finset ι) (f : ι → Series)
    (hf : ∀ i ∈ t, NonnegCoeffs (f i)) : NonnegCoeffs (∑ i ∈ t, f i) := fun n => by
  rw [map_sum]
  exact Finset.sum_nonneg fun i hi => hf i hi n

private theorem shifted_poch (x : Series) (i : ℕ) :
    (1-x) * poch (x*q) i = poch x i * (1-x*q^i) := by
  induction i with
  | zero => simp [poch]
  | succ i ih =>
    rw [poch_succ, ← mul_assoc, ih, poch_succ, pow_succ]
    ring

private def kernelSum (h : ℕ) (x : Series) : Series :=
  ∑ i ∈ range (h+1), gauss h i * x^(h-i) * poch (x*q) i

private def residualSum (h : ℕ) (x : Series) : Series :=
  ∑ i ∈ range (h+1), gauss h i * x^(h-i) * q^i * poch x i

private theorem split_kernel (h : ℕ) (x : Series) :
    (1-x) * kernelSum h x = 1 - x * residualSum h x := by
  unfold kernelSum residualSum
  conv_rhs => rw [← finite_partition_of_unity h x]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination gauss h i * x^(h-i) * shifted_poch x i

/-- Inverse of the finite product (q;q)_h. -/
def invFactorial (h : ℕ) : Series := ∏ j ∈ range h, geom (j+1)

private theorem invFactorial_cancel (h : ℕ) : invFactorial h * poch q h = 1 := by
  induction h with
  | zero => simp [invFactorial, poch]
  | succ h ih =>
    have hf : invFactorial (h+1) = invFactorial h * geom (h+1) := by
      simp only [invFactorial, Finset.prod_range_succ]
    rw [hf, poch_succ, ← pow_succ' q]
    calc
      _ = (invFactorial h * poch q h) * (geom (h+1) * (1-q^(h+1))) := by ring
      _ = _ := by rw [ih, geom_cancel (by omega : 0 < h+1), mul_one]

/-- Second term of the published formula, indexed by i = l-1. -/
def hookSeries (m k : ℕ) : Series :=
  q^(m+k-1) * tail k *
    ∑ i ∈ range k, (q^(m-1))^(k-1-i) * poch (q^m) i *
      invFactorial i * invFactorial (k-1-i)

/-- The published difference of formal power series. -/
def difference (m k : ℕ) : Series :=
  q^(m-1) * geom (m-1) * part - hookSeries m k

private theorem normalize_hook (s h : ℕ) :
    hookSeries (s+1) (h+1) = q^s * q^(h+1) * part * kernelSum h (q^s) := by
  unfold hookSeries kernelSum
  simp only [Nat.succ_sub_one]
  rw [← part_poch_tail h, show s + 1 + (h+1) - 1 = s + (h+1) by omega, pow_add,
    pow_succ q s]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have e := gauss_factorial (h := h) (i := i) (by simpa using hi)
  rw [← e]
  have ei := invFactorial_cancel i
  have ej := invFactorial_cancel (h-i)
  calc
    _ = q^s*q^(h+1)*part*(gauss h i*(q^s)^(h-i)*poch (q^s*q) i) *
        ((invFactorial i * poch q i) * (invFactorial (h-i) * poch q (h-i))) := by ring
    _ = _ := by rw [ei, ej]; ring

private theorem residual_nonneg {s : ℕ} (hs : 0 < s) (h : ℕ) :
    NonnegCoeffs (part * residualSum h (q^s)) := by
  unfold residualSum
  rw [Finset.mul_sum]
  apply nn_sum
  intro i _
  have eqn : part * (gauss h i * (q^s)^(h-i) * q^i * poch (q^s) i) =
      gauss h i * q^(s*(h-i)) * q^i * (part * poch (q^s) i) := by
    rw [pow_mul]; ring
  rw [eqn]
  exact nn_mul (nn_mul (nn_mul (gauss_nonneg h i) (nn_qpow _)) (nn_qpow _))
    (part_poch_nonneg hs i)

private def remainderSeries (s h : ℕ) : Series :=
  geom s * (part * (1-q^(h+1)) + q^((h+1)+s) * (part * residualSum h (q^s)))

private theorem positive_expansion {s : ℕ} (hs : 0 < s) (h : ℕ) :
    difference (s+1) (h+1) = q^s * remainderSeries s h := by
  unfold difference remainderSeries
  rw [Nat.succ_sub_one, normalize_hook, pow_add]
  calc
    _ = q^s * geom s * (part - q^(h+1) * part * ((1-q^s) * kernelSum h (q^s))) := by
      linear_combination q^s * q^(h+1) * part * kernelSum h (q^s) * geom_cancel hs
    _ = _ := by rw [split_kernel]; ring

private theorem remainder_pos {s h : ℕ} (hs : 0 < s) (hh : 0 < h) (n : ℕ) :
    0 < coeff n (remainderSeries s h) := by
  let f := part * (1-q^(h+1)) + q^((h+1)+s) * (part * residualSum h (q^s))
  have extra := nn_mul (nn_qpow ((h+1)+s)) (residual_nonneg hs h)
  have hp (j : ℕ) : 0 < coeff j f := by
    dsimp only [f]
    rw [map_add]
    exact add_pos_of_pos_of_nonneg (part_cancel_pos (by omega) j) (extra j)
  have hc := congrArg (PowerSeries.constantCoeff (R := ℤ)) (geom_cancel hs)
  have hc' : coeff 0 (geom s) = 1 := by
    simpa [q, PowerSeries.coeff_zero_eq_constantCoeff, zero_pow hs.ne'] using hc
  change 0 < coeff n (geom s * f)
  rw [PowerSeries.coeff_mul]
  have hterm := Finset.single_le_sum
    (s := Finset.HasAntidiagonal.antidiagonal n) (f := fun z : ℕ × ℕ => coeff z.1 (geom s) * coeff z.2 f)
    (fun z _ => mul_nonneg (geom_nonneg hs z.1) (hp z.2).le)
    (show (0,n) ∈ Finset.HasAntidiagonal.antidiagonal n by simp)
  simp only [hc', one_mul] at hterm
  exact (hp n).trans_le hterm

/-- Exact support of the strictly positive coefficients in Conjecture 1. -/
theorem coefficient_support {m k n : ℕ} (hm : 2 ≤ m) (hk : m ≤ k) :
    (0 < coeff n (difference m k) ↔ m-1 ≤ n) ∧
    (coeff n (difference m k) = 0 ↔ n < m-1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hs : 0 < s := by omega
  have hh : 0 < h := by omega
  rw [positive_expansion hs, show q = PowerSeries.X by rfl, PowerSeries.coeff_X_pow_mul']
  simp only [Nat.succ_sub_one]
  by_cases hn : s ≤ n
  · simp [hn, remainder_pos hs hh (n-s), ne_of_gt (remainder_pos hs hh (n-s))]
  · simp [hn, Nat.lt_of_not_ge hn]

/-- Coefficientwise positivity of the displayed q-series in Conjecture 1. -/
theorem conjecture_one {m k : ℕ} (hm : 2 ≤ m) (hk : m ≤ k) (n : ℕ) :
    0 ≤ coeff n (difference m k) := by
  have H := coefficient_support (n := n) hm hk
  by_cases h : m-1 ≤ n
  · exact (H.1.mpr h).le
  · rw [H.2.mpr (by omega)]

end
end ColumnHooks

namespace ColumnHooks

open Finset
open PowerSeries (coeff)

noncomputable section

private theorem restored_pos {s h : ℕ} (hs : 0 < s) (hh : 0 < h) (n : ℕ) :
    0 < coeff n (geom s * (part * poch (q^s) h)) := by
  rw [euler_poch hs]
  change 0 < coeff n (euler (· = s) * euler (fun d => d < s ∨ s+h ≤ d))
  rw [euler_split _ _ (fun d => d ≤ s ∨ s+h ≤ d) (by intros; omega) (by intros; omega)]
  simp only [euler, PowerSeries.coeff_mk, Nat.cast_pos, Finset.card_pos]
  refine ⟨Nat.Partition.ofSums n (Multiset.replicate n 1) (by simp), ?_⟩
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  intro d hd
  rw [Nat.Partition.ofSums_parts] at hd
  have : d = 1 := Multiset.eq_of_mem_replicate (Multiset.mem_filter.mp hd).1
  omega

private def shiftedResidual (s h : ℕ) : Series :=
  ∑ i ∈ range (h+1), q^((s-1)*(h-i)) *
    (gauss h i * (geom s * (part * poch (q^s) i)))

private theorem shiftedResidual_pos {s h : ℕ} (hs : 0 < s) (hh : 0 < h) (n : ℕ) :
    0 < coeff n (shiftedResidual s h) := by
  unfold shiftedResidual
  rw [Finset.sum_range_succ, map_add]
  apply add_pos_of_nonneg_of_pos
  · apply nn_sum (range h) _ _ n
    intro i _
    exact nn_mul (nn_qpow _) (nn_mul (gauss_nonneg h i)
      (nn_mul (geom_nonneg hs) (part_poch_nonneg hs i)))
  · simpa [gauss_top] using restored_pos hs hh n

private theorem residual_extract {s : ℕ} (hs : 0 < s) (h : ℕ) :
    geom s * (part * residualSum h (q^s)) = q^h * shiftedResidual s h := by
  unfold residualSum shiftedResidual
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ h := by simpa using hi
  have expEq : s*(h-i)+i = h + (s-1)*(h-i) := by
    have hs' : s = (s-1)+1 := by omega
    conv_lhs => lhs; lhs; rw [hs']
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc
    _ = q^(s*(h-i)+i) * (gauss h i * (geom s * (part * poch (q^s) i))) := by
      rw [pow_add, pow_mul]
      ring
    _ = _ := by rw [expEq, pow_add]; ring

private theorem shift_extract {s : ℕ} (hs : 0 < s) (h : ℕ) :
    q^s * geom s * part - q^s * part * kernelSum h (q^s) =
      q^(2*s+h) * shiftedResidual s h := by
  calc
    _ = q^s * geom s * part * (1 - (1-q^s)*kernelSum h (q^s)) := by
      linear_combination q^s * part * kernelSum h (q^s) * geom_cancel hs
    _ = q^(s+s) * (geom s * (part * residualSum h (q^s))) := by
      rw [split_kernel,pow_add]
      ring
    _ = _ := by rw [residual_extract hs, show 2*s+h = (s+s)+h by omega, pow_add]; ring

/-- The marked-part coefficient exceeds the shifted hook coefficient exactly
from degree 2(m-1)+(k-1) onward. -/
theorem shifted_support {m k n : ℕ} (hm : 2 ≤ m) (hk : m ≤ k) :
    let D := coeff n (q^(m-1) * geom (m-1) * part) - coeff (n+k) (hookSeries m k)
    (0 < D ↔ 2*(m-1)+(k-1) ≤ n) ∧ (D = 0 ↔ n < 2*(m-1)+(k-1)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  dsimp only
  simp only [Nat.succ_sub_one, normalize_hook]
  have E : q^s * q^(h+1) * part * kernelSum h (q^s) =
      q^(h+1) * (q^s * part * kernelSum h (q^s)) := by ring
  have hs : 0 < s := by omega
  have hh : 0 < h := by omega
  rw [E, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel,
    ← map_sub, shift_extract hs, PowerSeries.coeff_X_pow_mul']
  by_cases H : 2*s+h ≤ n
  · have pos := shiftedResidual_pos hs hh (n-(2*s+h))
    simp [H,pos,ne_of_gt pos]
  · simp [H, Nat.lt_of_not_ge H]

#print axioms ColumnHooks.conjecture_one
#print axioms ColumnHooks.coefficient_support
#print axioms ColumnHooks.shifted_support

end
end ColumnHooks
