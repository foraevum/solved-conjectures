import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A negative elementary coefficient for spiders with one short leg

The target is Conjecture 3.5 of arXiv:2112.06619v1.
The length series uses the elementary generators as the coefficients of
`E`. On a finite alphabet of color weights, `E` is the product of
`1 + weight * X` over the colors. The proof starts with the proper-coloring
recursion at a vertex of prescribed color.
-/

namespace WangWangSpider35

noncomputable section

set_option linter.unusedSimpArgs false

open Finset PowerSeries

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Proper colorings of an arm of length `n` adjoining a vertex of color `i`.
The fixed vertex's weight is excluded. -/
def arm (w : ι → R) : ℕ → ι → R
  | 0, _ => 1
  | n + 1, i => ∑ j ∈ univ.erase i, w j * arm w n j

/-- Weight enumerator of proper colorings of a path on `n` vertices. -/
def colorPath (w : ι → R) : ℕ → R
  | 0 => 1
  | n + 1 => ∑ i, w i * arm w n i

/-- Weight enumerator for the three arms sharing a single center. -/
def colorSpider (w : ι → R) (a b : ℕ) : R :=
  ∑ i, w i * arm w a i * arm w b i * arm w 1 i

private theorem arm_succ (w : ι → R) (n : ℕ) (i : ι) :
    arm w (n+1) i = colorPath w (n+1) - w i * arm w n i := by
  change (∑ j ∈ univ.erase i, w j * arm w n j) = (∑ j, w j * arm w n j) - w i * arm w n i
  have h := sum_erase_add (univ : Finset ι) (fun j => w j * arm w n j) (mem_univ i)
  linear_combination h

private theorem path_join (w : ι → R) (a b : ℕ) :
    ∑ i, w i * arm w a i * arm w b i = colorPath w (a+b+1) := by
  induction b generalizing a with
  | zero => simp [arm, colorPath]
  | succ b ih =>
    have h : ∑ i, w i * arm w a i * arm w (b+1) i =
        ∑ i, w i * arm w (a+1) i * arm w b i := by
      simp_rw [arm_succ, mul_sub, sub_mul, sum_sub_distrib]
      rw [← sum_mul, show (∑ i, w i * arm w a i) = colorPath w (a+1) from rfl]
      congr 1
      · simp_rw [mul_assoc (w _) (colorPath w _), mul_left_comm (w _) (colorPath w _)]
        rw [← mul_sum]
        rfl
      · exact sum_congr rfl fun i _ => by ring
    rw [h, ih, show a + 1 + b + 1 = a + (b + 1) + 1 by omega]

/-- The one-short-leg spider identity, from its proper-coloring sum. -/
theorem colorSpider_identity (w : ι → R) (a b : ℕ) :
    colorSpider w a b =
      colorPath w (a+b+2) + colorPath w 1 * colorPath w (a+b+1) -
        colorPath w (b+1) * colorPath w (a+1) := by
  have h := path_join w a (b+1)
  simp_rw [arm_succ w b, mul_sub, sum_sub_distrib, ← sum_mul] at h
  change colorPath w (a+1) * colorPath w (b+1) - _ = _ at h
  unfold colorSpider
  simp_rw [arm_succ w 0, show ∀ i, arm w 0 i = 1 from fun _ => rfl, mul_one, mul_sub, sum_sub_distrib, ← sum_mul]
  rw [path_join]
  have h' : (∑ i, w i * arm w a i * (w i * arm w b i)) =
      ∑ i, w i * arm w a i * arm w b i * w i :=
    sum_congr rfl fun _ _ => by ring
  rw [h', show a+(b+1)+1 = a+b+2 by omega] at h
  linear_combination h

/-- Elementary-variable path series, with length variable `X`. -/
def pathSeries (E : PowerSeries R) : PowerSeries R :=
  E * invOfUnit (E - X * derivative E) 1

private theorem pathSeries_spec (E : PowerSeries R) (hE : constantCoeff E = 1) :
    pathSeries E * (E - X * derivative E) = E := by
  rw [pathSeries, mul_assoc, invOfUnit_mul, mul_one]
  simp [hE]

/-- Elementary specialization for a finite color alphabet. -/
def colorElementary (w : ι → R) : PowerSeries R := ∏ i, (1 + C (w i) * X)

omit [DecidableEq ι] in
/-- Each coefficient sums the squarefree products of the indicated size. -/
theorem colorElementary_coeff (w : ι → R) (n : ℕ) :
    coeff n (colorElementary w) = ∑ t ∈ univ.powersetCard n, ∏ i ∈ t, w i := by
  classical
  rw [colorElementary, prod_one_add, map_sum, powersetCard_eq_filter, sum_filter]
  apply sum_congr rfl
  intro t _
  rw [prod_mul_distrib, ← map_prod, prod_const, coeff_C_mul_X_pow]
  simp [eq_comm]

private theorem colorSeries_eq (w : ι → R) :
    mk (colorPath w) = pathSeries (colorElementary w) := by
  let P : PowerSeries R := mk (colorPath w)
  let A (i : ι) : PowerSeries R := mk (fun n => arm w n i)
  let f (i : ι) : PowerSeries R := 1 + C (w i) * X
  have ha (i : ι) : A i * f i = P := by
    unfold f
    rw [mul_add, mul_one, ← mul_assoc]
    ext n
    cases n with
    | zero => simp only [map_add, coeff_zero_mul_X, add_zero, A, P, coeff_mk, arm, colorPath]
    | succ n =>
      simp [A, P, coeff_succ_mul_X, coeff_mul_C, arm_succ, mul_comm]
  have hp : P - 1 = ∑ i, (A i * C (w i)) * X := by
    ext n
    cases n with
    | zero => simp only [map_sub, map_sum, coeff_zero_mul_X, sum_const_zero, P, coeff_mk,
        colorPath, coeff_zero_one, sub_self]
    | succ n =>
      simp [P, A, coeff_succ_mul_X, coeff_mul_C, coeff_one, colorPath, mul_comm]
  let E := colorElementary w
  have hd (s : Finset ι) :
      (∑ i ∈ s, A i * C (w i)) * (∏ j ∈ s, f j) =
        P * derivative (∏ j ∈ s, f j) := by
    induction s using Finset.induction_on with
    | empty => simp [derivative_one]
    | @insert i s hi ih =>
      rw [sum_insert hi, prod_insert hi, Derivation.leibniz]
      have hh : derivative (f i) = C (w i) := by simp [f, derivative_C_mul_X]
      rw [hh]
      simp only [smul_eq_mul]
      linear_combination C (w i) * (∏ j ∈ s, f j) * ha i + f i * ih
  have hx : (P - 1) * E = P * (X * derivative E) := by
    rw [hp, ← sum_mul]
    change _ * (∏ j, f j) = P * (X * derivative (∏ j, f j))
    linear_combination X * hd univ
  have hE : constantCoeff E = 1 := by simp [E, colorElementary, map_prod]
  have hu : (E - X * derivative E) * invOfUnit (E - X * derivative E) 1 = 1 :=
    mul_invOfUnit _ _ (by simp [hE])
  change P = E * _
  calc
    P = P * ((E-X*derivative E) * invOfUnit (E-X*derivative E) 1) := by rw [hu, mul_one]
    _ = E * invOfUnit (E-X*derivative E) 1 := by
      rw [← mul_assoc]
      congr 1
      linear_combination hx

/-- The elementary series evaluated in the spider path decomposition. -/
def spiderElementary (E : PowerSeries R) (a b : ℕ) : R :=
  let P := pathSeries E
  coeff (a+b+2) P + coeff 1 P * coeff (a+b+1) P -
    coeff (b+1) P * coeff (a+1) P

/-- Evaluation at the elementary symmetric functions of any finite color
alphabet recovers the actual proper-coloring enumerator. -/
theorem spiderElementary_colors (w : ι → R) (a b : ℕ) :
    spiderElementary (colorElementary w) a b = colorSpider w a b := by
  simp [spiderElementary, ← colorSeries_eq, colorSpider_identity]

/-- The full elementary-basis expansion uses one independent generator
for each positive part size. -/
def spiderPolynomial (a b : ℕ) : MvPolynomial ℕ ℤ :=
  spiderElementary (mk (fun n => if n = 0 then 1 else MvPolynomial.X n)) a b

private theorem pathSeries_map {S : Type*} [CommRing S] (f : R →+* S) (E : PowerSeries R)
    (hE : constantCoeff E = 1) : map f (pathSeries E) = pathSeries (map f E) := by
  have hd : map f (derivative E) = derivative (map f E) := by
    ext n
    simp [coeff_derivative]
  have h := congrArg (map f) (pathSeries_spec E hE)
  simp only [map_mul, map_sub, PowerSeries.map_X, hd] at h
  have h0E : constantCoeff (map f E) = 1 := by
    change f (constantCoeff E) = 1
    rw [hE, map_one]
  have h0 : constantCoeff (map f E - X * derivative (map f E)) = 1 := by simp [h0E]
  have hu := mul_invOfUnit _ (1 : Sˣ) h0
  change map f (pathSeries E) = map f E * _
  calc
    map f (pathSeries E) = map f (pathSeries E) *
        ((map f E - X * derivative (map f E)) * invOfUnit _ 1) := by rw [hu, mul_one]
    _ = _ := by rw [← mul_assoc, h]

/-- Substituting any commutative-ring values for the elementary generators
agrees with direct evaluation of the path-series expression. -/
theorem spiderPolynomial_specializes (E : PowerSeries R) (hE : constantCoeff E = 1) (a b : ℕ) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun n => if n=0 then 0 else coeff n E) (spiderPolynomial a b) =
      spiderElementary E a b := by
  let f := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun n => if n=0 then 0 else coeff n E)
  let U : PowerSeries (MvPolynomial ℕ ℤ) := mk (fun n => if n=0 then 1 else MvPolynomial.X n)
  have hU : constantCoeff U = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [U]
  have hu : map f U = E := by
    ext n
    by_cases h : n = 0
    · subst n; simp [f, U, coeff_zero_eq_constantCoeff_apply E, hE]
    · simp [f, U, h]
  change f (spiderElementary U a b) = _
  simp only [spiderElementary, map_sub, map_add, map_mul, ← coeff_map, pathSeries_map f U hU, hu]

/-- The full expansion represents the proper-coloring symmetric function
on every finite alphabet. -/
theorem spiderPolynomial_colors (w : ι → R) (a b : ℕ) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun n => if n=0 then 0 else coeff n (colorElementary w))
      (spiderPolynomial a b) = colorSpider w a b := by
  rw [spiderPolynomial_specializes _ (by simp [colorElementary]), spiderElementary_colors]

/-- On independent color variables the specialization uses the standard
elementary symmetric polynomials. -/
theorem spiderPolynomial_esymm (a b : ℕ) :
    MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial ι ℤ))
      (fun n => if n=0 then 0 else MvPolynomial.esymm ι ℤ n) (spiderPolynomial a b) =
      colorSpider (MvPolynomial.X : ι → MvPolynomial ι ℤ) a b := by
  simpa only [colorElementary_coeff, MvPolynomial.esymm] using
    spiderPolynomial_colors (MvPolynomial.X : ι → MvPolynomial ι ℤ) a b

private abbrev Bi := PowerSeries (PowerSeries ℤ)
private abbrev Tri := PowerSeries Bi

/-- Keep only the generators of weights `d` and `d+1`, as independent
indeterminates in a bivariate series. The outermost variable marks length. -/
def twoElementary (d : ℕ) : Tri :=
  1 + C (C X) * X^d + C X * X^(d+1)

/-- Coefficient of the elementary basis element with `u` parts `d`
and one part `d+1`. -/
def spiderCoefficient (a b d u : ℕ) : ℤ :=
  coeff u (coeff 1 (spiderElementary (twoElementary d) a b))

/-- The exponent vector of the chosen elementary monomial. -/
def partIndex (d i j : ℕ) : ℕ →₀ ℕ :=
  Finsupp.single d i + Finsupp.single (d+1) j

private def project (d : ℕ) : MvPolynomial ℕ ℤ →+* Bi :=
  MvPolynomial.eval₂Hom (Int.castRingHom Bi)
    (fun n => if n = d then C X else if n = d+1 then X else 0)

private theorem project_coeff (d : ℕ) (p : MvPolynomial ℕ ℤ) (i j : ℕ) :
    coeff i (coeff j (project d p)) = p.coeff (partIndex d i j) := by
  induction p using MvPolynomial.induction_on generalizing i j with
  | C r =>
    have hr : (r : Bi) = C (C r) := by simp
    have hz : (0 = partIndex d i j) ↔ i = 0 ∧ j = 0 := by
      constructor
      · intro h
        exact ⟨by simpa [partIndex, Finsupp.single_apply] using congr($h d).symm,
          by simpa [partIndex, Finsupp.single_apply] using congr($h (d+1)).symm⟩
      · rintro ⟨rfl, rfl⟩
        simp [partIndex]
    simp only [project, MvPolynomial.eval₂Hom_C, Int.coe_castRingHom, hr, MvPolynomial.coeff_C, hz]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp only [coeff_C, hi, hj, ite_true, ite_false, and_true, and_false, false_and, true_and, map_zero]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    have hx : project d (MvPolynomial.X n) =
        (if n = d then C X else if n = d+1 then X else 0) := by simp [project]
    rw [map_mul, hx]
    by_cases hd : n = d
    · subst n
      cases i with
      | zero =>
        simp [coeff_mul_C, MvPolynomial.coeff_mul_X', Finsupp.mem_support_iff, partIndex,
          Finsupp.single_apply, Nat.succ_ne_self]
      | succ i =>
        have h : partIndex d (i+1) j = partIndex d i j + Finsupp.single d 1 := by
          simp [partIndex, Finsupp.single_add, add_right_comm]
        simp [h, coeff_mul_C, coeff_succ_mul_X, hp]
    · by_cases he : n = d+1
      · subst n
        cases j with
        | zero =>
          simp [hd, MvPolynomial.coeff_mul_X', Finsupp.mem_support_iff, partIndex, Finsupp.single_apply]
        | succ j =>
          have h : partIndex d i (j+1) = partIndex d i j + Finsupp.single (d+1) 1 := by
            simp [partIndex, Finsupp.single_add, add_assoc]
          simp [hd, h, coeff_succ_mul_X, hp]
      · simp [hd, he, MvPolynomial.coeff_mul_X', Finsupp.mem_support_iff, partIndex,
          Finsupp.single_apply, Ne.symm hd, Ne.symm he]

/-- The projected coefficient is the ordinary monomial coefficient of the
full elementary-basis polynomial. -/
theorem spiderCoefficient_eq_coeff {d : ℕ} (hd : 2 ≤ d) (a b u : ℕ) :
    spiderCoefficient a b d u = (spiderPolynomial a b).coeff (partIndex d u 1) := by
  rw [← project_coeff]
  have hE : constantCoeff (twoElementary d) = 1 := by
    simp [twoElementary, show d ≠ 0 by omega]
  rw [spiderCoefficient, ← spiderPolynomial_specializes _ hE]
  congr 3
  unfold project
  congr 1
  funext n
  by_cases hn : n = 0 <;> by_cases h : n = d <;> by_cases hh : n = d+1 <;>
    simp_all [twoElementary, coeff_one, coeff_C_mul_X_pow]

private def slice (F : Tri) (i j : ℕ) : PowerSeries ℤ :=
  mk (fun n => coeff i (coeff j (coeff n F)))

@[simp] private theorem slice_coeff (F : Tri) (i j n : ℕ) :
    coeff n (slice F i j) = coeff i (coeff j (coeff n F)) := coeff_mk ..

@[simp] private theorem slice_add (F G : Tri) (i j : ℕ) :
    slice (F+G) i j = slice F i j + slice G i j := by ext n; simp

@[simp] private theorem slice_sub (F G : Tri) (i j : ℕ) :
    slice (F-G) i j = slice F i j - slice G i j := by ext n; simp

@[simp] private theorem slice_zero (i j : ℕ) : slice 0 i j = 0 := by ext n; simp

@[simp] private theorem slice_one (i j : ℕ) :
    slice 1 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  ext n
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hn : n = 0 <;>
    simp [coeff_one, hi, hj, hn]

@[simp] private theorem slice_nat_mul (c : ℕ) (F : Tri) (i j : ℕ) :
    slice (c * F) i j = c * slice F i j := by ext n; simp

private theorem slice_shift (F : Tri) (i j l : ℕ) :
    slice (F * X^l) i j = slice F i j * X^l := by
  ext n
  by_cases h : l ≤ n <;> simp [coeff_mul_X_pow', h]

@[simp] private theorem slice_y_zero (F : Tri) (j : ℕ) : slice (F * C (C X)) 0 j = 0 := by
  ext n
  simp [coeff_mul_C, coeff_zero_mul_X]

@[simp] private theorem slice_y_succ (F : Tri) (i j : ℕ) :
    slice (F * C (C X)) (i+1) j = slice F i j := by ext n; simp [coeff_mul_C, coeff_succ_mul_X]

@[simp] private theorem slice_z_zero (F : Tri) (i : ℕ) : slice (F * C X) i 0 = 0 := by
  ext n
  simp [coeff_mul_C, coeff_zero_mul_X]

@[simp] private theorem slice_z_succ (F : Tri) (i j : ℕ) :
    slice (F * C X) i (j+1) = slice F i j := by ext n; simp [coeff_mul_C, coeff_succ_mul_X]

private abbrev paths (d : ℕ) := pathSeries (twoElementary d)

private theorem paths_eq {d : ℕ} (hd : 2 ≤ d) :
    paths d = 1 + ((1 + ((d : Tri) * paths d - paths d)) * C (C X)) * X^d +
      ((1 + (d : Tri) * paths d) * C X) * X^(d+1) := by
  have h := pathSeries_spec (twoElementary d) (by
    simp [twoElementary, show d ≠ 0 by omega])
  change paths d * _ = _ at h
  have hder (v : Bi) (n : ℕ) : X * derivative (C v * X^n) = (n : Tri) * C v * X^n := by
    cases n with
    | zero => simp
    | succ n =>
      rw [derivative_C_mul_X_pow]
      simp only [Nat.add_sub_cancel, map_mul, map_natCast]
      rw [pow_succ]
      ring
  simp only [twoElementary, map_add, derivative_one, add_mul, mul_add, mul_zero, zero_add,
    hder, Nat.cast_add, Nat.cast_one] at h
  linear_combination h

private theorem path00 {d : ℕ} (hd : 2 ≤ d) : slice (paths d) 0 0 = 1 := by
  have h := congrArg (fun F => slice F 0 0) (paths_eq hd)
  simpa [slice_shift] using h

private theorem path10 {d : ℕ} (hd : 2 ≤ d) (i : ℕ) :
    slice (paths d) (i+1) 0 = C ((d:ℤ) * (d-1)^i) * X^(d*(i+1)) := by
  induction i with
  | zero =>
    have h := congrArg (fun F => slice F 1 0) (paths_eq hd)
    simpa [slice_shift, path00 hd, map_natCast] using h
  | succ i ih =>
    have h := congrArg (fun F => slice F (i+1+1) 0) (paths_eq hd)
    simp only [slice_add, slice_shift, slice_z_zero, slice_y_succ, slice_one,
      slice_nat_mul, slice_sub, ih] at h
    simp [pow_succ, pow_add, Nat.mul_add, map_mul, map_pow, map_sub, map_natCast] at h ⊢
    linear_combination h

private theorem path01 {d : ℕ} (hd : 2 ≤ d) :
    slice (paths d) 0 1 = C ((d:ℤ)+1) * X^(d+1) := by
  have h := congrArg (fun F => slice F 0 1) (paths_eq hd)
  simpa [slice_shift, path00 hd, map_add, map_natCast, add_comm] using h

private def mixed (d i : ℕ) : ℤ :=
  ((d:ℤ)+1) * (d-1)^i + i * d^2 * (d-1)^(i-1)

private theorem path11 {d : ℕ} (hd : 2 ≤ d) (i : ℕ) :
    slice (paths d) i 1 = C (mixed d i) * X^(d*i+(d+1)) := by
  induction i with
  | zero => simpa [mixed] using path01 hd
  | succ i ih =>
    have h := congrArg (fun F => slice F (i+1) 1) (paths_eq hd)
    simp only [slice_add, slice_sub, slice_one, slice_shift, slice_y_succ,
      slice_z_succ, slice_nat_mul, ih, path10 hd] at h
    simp [mixed, Nat.mul_add, Nat.cast_add, pow_add, map_natCast, map_mul, map_add, map_sub,
      map_pow] at h ⊢
    cases i with
    | zero => simp [map_natCast, pow_succ] at h ⊢; linear_combination h
    | succ i => simp [Nat.cast_add, pow_succ] at h ⊢; linear_combination h

private theorem short_const {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    constantCoeff (coeff (d*k) (paths d)) = C ((d:ℤ)*(d-1)^(k-1)) * X^k := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  ext i
  rw [← slice_coeff]
  cases i with
  | zero =>
    rw [path00 hd, coeff_one, coeff_C_mul_X_pow]
    simp [show d*k ≠ 0 by positivity, show 0 ≠ k by omega]
  | succ i =>
    rw [path10 hd, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    by_cases hi : i+1 = k
    · subst k; simp
    · simp [hi, Ne.symm hi, show d*k ≠ d*(i+1) from fun h =>
        hi ((Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) h).symm)]

private theorem short_linear {d k : ℕ} (hd : 2 ≤ d) :
    coeff 1 (coeff (d*k) (paths d)) = 0 := by
  ext i
  rw [← slice_coeff, path11 hd, coeff_C_mul_X_pow]
  have h : d*k ≠ d*i+(d+1) := by
    intro he
    have hm := congrArg (· % d) he
    simp [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < d by omega)] at hm
  simp [h, Ne.symm h]

private theorem singleton_path_zero {d : ℕ} (hd : 2 ≤ d) : coeff 1 (paths d) = 0 := by
  have h := congrArg (coeff (R:=Bi) 1) (paths_eq hd)
  simpa [coeff_one, coeff_mul_X_pow', show ¬d ≤ 1 by omega,
    show ¬d+1 ≤ 1 by omega] using h

private theorem coeff_decomposition {d k v a b : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hb : b+1 = d*k) (ha : a+1 = d*v+(d+1)) :
    spiderCoefficient a b d (v+k) = mixed d (v+k) -
      (d:ℤ)*(d-1)^(k-1) * mixed d v := by
  have hn : a+b+2 = d*(v+k)+(d+1) := by rw [Nat.mul_add]; omega
  unfold spiderCoefficient spiderElementary
  change coeff (v+k) (coeff 1 (coeff (a+b+2) (paths d) +
    coeff 1 (paths d) * coeff (a+b+1) (paths d) -
    coeff (b+1) (paths d) * coeff (a+1) (paths d))) = _
  rw [singleton_path_zero hd, zero_mul, add_zero, hb, ha, hn, map_sub,
    coeff_one_mul, short_linear hd, zero_mul, zero_add, short_const hd hk, map_sub]
  rw [← mul_assoc, coeff_mul_X_pow, coeff_mul_C, ← slice_coeff, ← slice_coeff,
    path11 hd, path11 hd, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  simp [mul_comm]

private theorem factor_mixed {d k v : ℕ} (hk : 2 ≤ k) (hv : 1 ≤ v)
    (hs : v+k+1 = d*k^2) :
    mixed d (v+k) - (d:ℤ)*(d-1)^(k-1)*mixed d v =
      (d-1 : ℤ)^(v+k-2) * (1 - (d:ℤ)^3*k*(k-1)) := by
  have hcast : (v:ℤ)+k+1 = d*k^2 := by exact_mod_cast hs
  let p := k-2
  let q := v-1
  have h0 : v+k = q+p+3 := by dsimp [p,q]; omega
  have h1 : v+k-1 = q+p+2 := by omega
  have h2 : v+k-2 = q+p+1 := by omega
  have h3 : k-1 = p+1 := by dsimp [p]; omega
  have h4 : v = q+1 := by dsimp [q]; omega
  have h5 : v-1 = q := rfl
  have hk' : k = p+2 := by dsimp [p]; omega
  unfold mixed
  rw [h1, h2, h3, h5, h0, h4, hk']
  rw [h4, hk'] at hcast
  push_cast at hcast ⊢
  simp only [pow_add, pow_succ, pow_zero, one_mul]
  linear_combination -((d:ℤ)-1)^q * ((d:ℤ)-1)^p * ((d:ℤ)-1) * (d:ℤ)^2 * hcast

/-- Exact coefficient for every composite `b+1 = d*k`. -/
theorem composite_coefficient {b d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (hb : b+1 = d*k) :
    spiderCoefficient (b^2+b) b d (d*k^2-1) =
      ((d:ℤ)-1)^(d*k^2-1-2) * (1 - (d:ℤ)^3*k*(k-1)) := by
  let v := d*k^2-1-k
  have hsq : k ≤ k^2 := by
    simpa [pow_two] using Nat.le_mul_of_pos_right k (by omega : 0 < k)
  have hbig : k+2 ≤ d*k^2 := calc
    k+2 ≤ 2*k^2 := by omega
    _ ≤ d*k^2 := Nat.mul_le_mul_right _ hd
  have hv : 1 ≤ v := by dsimp [v]; omega
  have hs : v+k+1 = d*k^2 := by dsimp [v]; omega
  have ha : b^2+b+1 = d*v+(d+1) := by
    have h := congrArg (d * ·) hs
    rw [Nat.mul_add, Nat.mul_add] at h
    have hh := congrArg (· ^ 2) hb
    nlinarith
  rw [show d*k^2-1 = v+k by omega, coeff_decomposition hd (by omega) hb ha, factor_mixed hk hv hs]

private theorem factor_negative {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) (u : ℕ) :
    ((d:ℤ)-1)^u * (1 - (d:ℤ)^3*k*(k-1)) < 0 := by
  have d2 : 2 ≤ (d:ℤ) := by exact_mod_cast hd
  have k2 : 2 ≤ (k:ℤ) := by exact_mod_cast hk
  have h3 : 8 ≤ (d:ℤ)^3 := by nlinarith [mul_self_nonneg (d:ℤ), pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) d2 3]
  have hh := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (k:ℤ) by omega)
  have hj := mul_le_mul_of_nonneg_right hh (show 0 ≤ (k:ℤ)-1 by omega)
  apply mul_neg_of_pos_of_neg (pow_pos (by omega) _)
  nlinarith [mul_nonneg (show 0 ≤ (k:ℤ)-2 by omega) (show 0 ≤ (k:ℤ)-1 by omega)]

/-- The 626-vertex witness of shape `(6,5^124)`. -/
theorem witness_626 :
    spiderCoefficient 600 24 5 124 = -2499 * 4^122 ∧
    spiderCoefficient 600 24 5 124 < 0 := by
  have h := composite_coefficient (b:=24) (d:=5) (k:=5) (by decide) (by decide) (by decide)
  have hw : spiderCoefficient 600 24 5 124 = -2499 * 4^122 := by
    norm_num at h ⊢
    exact h
  exact ⟨hw, by rw [hw]; norm_num⟩

/-- An unbounded family satisfying both congruence restrictions of the conjecture. -/
theorem infinite_family (t : ℕ) :
    let b := 30*t+24
    let k := 6*t+5
    2 ≤ b ∧ b % 2 = 0 ∧ b % 3 ≠ 2 ∧ t ≤ b ∧
      spiderCoefficient (b^2+b) b 5 (5*k^2-1) < 0 := by
  dsimp
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rw [composite_coefficient (by decide : 2 ≤ 5) (by omega : 2 ≤ 6*t+5) (by omega)]
  exact factor_negative (by decide) (by omega) _

/-- The full polynomial coefficient in the independent elementary variables. -/
theorem spiderPolynomial_coefficient {b d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (hb : b+1 = d*k) :
    (spiderPolynomial (b^2+b) b).coeff (partIndex d (d*k^2-1) 1) =
      ((d:ℤ)-1)^(d*k^2-1-2) * (1 - (d:ℤ)^3*k*(k-1)) :=
  (spiderCoefficient_eq_coeff hd _ _ _).symm.trans (composite_coefficient hd hk hb)

/-- Every elementary-basis coefficient of the spider is nonnegative. -/
def EPositive (a b : ℕ) : Prop := ∀ m, 0 ≤ (spiderPolynomial a b).coeff m

theorem composite_not_ePositive {b d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (hb : b+1 = d*k) : ¬ EPositive (b^2+b) b := by
  intro h
  have hn := h (partIndex d (d*k^2-1) 1)
  rw [← spiderCoefficient_eq_coeff hd, composite_coefficient hd hk hb] at hn
  exact (not_lt_of_ge hn) (factor_negative hd hk _)

theorem unbounded_counterexamples (N : ℕ) :
    ∃ b ≥ N, 2 ≤ b ∧ b % 2 = 0 ∧ b % 3 ≠ 2 ∧ ¬ EPositive (b^2+b) b := by
  refine ⟨30*N+24, by omega, by omega, by omega, by omega, ?_⟩
  exact composite_not_ePositive (d:=5) (k:=6*N+5) (by decide) (by omega) (by omega)

/-- The proposed universal positivity statement fails at `b = 24`. -/
theorem conjecture_false :
    ¬ (∀ b : ℕ, 2 ≤ b → b % 2 = 0 → b % 3 ≠ 2 → EPositive (b^2+b) b) := by
  intro h
  exact composite_not_ePositive (d:=5) (k:=5) (b:=24) (by decide) (by decide) (by decide)
    (h 24 (by decide) (by decide) (by decide))

#print axioms colorElementary_coeff
#print axioms spiderPolynomial_specializes
#print axioms colorSpider_identity
#print axioms spiderElementary_colors
#print axioms spiderPolynomial_colors
#print axioms spiderPolynomial_esymm
#print axioms spiderCoefficient_eq_coeff
#print axioms composite_coefficient
#print axioms spiderPolynomial_coefficient
#print axioms witness_626
#print axioms infinite_family
#print axioms composite_not_ePositive
#print axioms unbounded_counterexamples
#print axioms conjecture_false

end
end WangWangSpider35
