import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A counterexample to Conjecture 5.14 of *Tropical Ehrhart theory and tropical volume*
(doi:10.1007/s40687-020-00228-1). We use the exponentiated, max-times model of
Remark 3.7. A tropical coefficient of negative infinity corresponds to weight zero.
Taking the maximum weight to be the dilation factor incorporates ordinary dilation.
-/

namespace LohoSchymura514

open Filter Polynomial
open scoped Topology BigOperators

/-- Rows are coordinates and columns are generators in the canonical tropical lattice. -/
def witness : Matrix (Fin 3) (Fin 4) ℕ :=
  !![1, 2, 2, 2; 0, 0, 1, 1; 1, 1, 1, 2]

/-- An order-one tropical minor is a single matrix entry. -/
def minorOne (M : Matrix (Fin 3) (Fin 4) ℕ) : ℕ :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => M i j

theorem witness_minor : minorOne witness = 2 := by decide

private def max4 (a b c d : ℝ) := max a (max b (max c d))

private theorem max4_mono {a b c d A B C D : ℝ}
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) :
    max4 a b c d ≤ max4 A B C D :=
  max_le_max ha (max_le_max hb (max_le_max hc hd))

private theorem mul_max4 (h a b c d : ℝ) (hh : 0 ≤ h) :
    h * max4 a b c d = max4 (h*a) (h*b) (h*c) (h*d) := by
  simp [max4, mul_max_of_nonneg _ _ hh]

/-- Points of the dilated exponentiated tropical hull, in nonnegative integer coordinates. -/
def InHull (M : Matrix (Fin 3) (Fin 4) ℕ) (b s : ℕ) (p : ℕ × ℕ × ℕ) : Prop :=
  ∃ w : Fin 4 → ℝ, (∀ j, 0 ≤ w j) ∧ max4 (w 0) (w 1) (w 2) (w 3) = s ∧
    ∀ i : Fin 3, (![p.1, p.2.1, p.2.2] i : ℝ) =
      max4 (w 0 * b ^ M i 0) (w 1 * b ^ M i 1)
           (w 2 * b ^ M i 2) (w 3 * b ^ M i 3)

noncomputable def latticeCount (M : Matrix (Fin 3) (Fin 4) ℕ) (b s : ℕ) : ℕ :=
  Nat.card {p : ℕ × ℕ × ℕ // InHull M b s p}

/-- The max-times hull of the exponentiated generators at ordinary scale one. -/
def ExponentiatedHull (M : Matrix (Fin 3) (Fin 4) ℕ) (b : ℕ) (u : Fin 3 → ℝ) : Prop :=
  ∃ w : Fin 4 → ℝ, (∀ j, 0 ≤ w j) ∧ max4 (w 0) (w 1) (w 2) (w 3) = 1 ∧
    ∀ i, u i = max4 (w 0 * b ^ M i 0) (w 1 * b ^ M i 1)
                    (w 2 * b ^ M i 2) (w 3 * b ^ M i 3)

/-- Finite active weights and omitted generators encode all weights in the max-plus
semiring, including negative infinity. Coordinate maxima are specified by upper bounds
and an attaining generator. -/
def TropicalHull (M : Matrix (Fin 3) (Fin 4) ℕ) (v : Fin 3 → ℝ) : Prop :=
  ∃ (active : Finset (Fin 4)) (w : Fin 4 → ℝ),
    (∀ j ∈ active, w j ≤ 0) ∧ (∃ j ∈ active, w j = 0) ∧
    ∀ i, (∀ j ∈ active, w j + M i j ≤ v i) ∧
         (∃ j ∈ active, w j + M i j = v i)

private theorem max4_eq_iff (w : Fin 4 → ℝ) (t : ℝ) :
    max4 (w 0) (w 1) (w 2) (w 3) = t ↔
      (∀ j, w j ≤ t) ∧ (∃ j, w j = t) := by
  have H : ∀ j, w j ≤ max4 (w 0) (w 1) (w 2) (w 3) := by
    intro j
    fin_cases j <;> simp [max4, le_max_iff]
  have E : ∃ j, w j = max4 (w 0) (w 1) (w 2) (w 3) := by
    unfold max4
    rcases max_choice (w 0) (max (w 1) (max (w 2) (w 3))) with h|h
    · exact ⟨0,h.symm⟩
    rw [h]
    rcases max_choice (w 1) (max (w 2) (w 3)) with h|h
    · exact ⟨1,h.symm⟩
    rw [h]
    rcases max_choice (w 2) (w 3) with h|h
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
  constructor
  · rintro rfl
    exact ⟨H,E⟩
  · rintro ⟨le,⟨j,hj⟩⟩
    exact le_antisymm (max_le (le 0) (max_le (le 1) (max_le (le 2) (le 3)))) (hj ▸ H j)

/-- Coordinatewise exponentiation takes the literal normalized max-plus hull to its
max-times representation. Zero coefficients in max-times give the omitted generators. -/
theorem tropicalHull_iff_exponentiated (M : Matrix (Fin 3) (Fin 4) ℕ) (b : ℕ)
    (hb : 2 ≤ b) (v : Fin 3 → ℝ) :
    TropicalHull M v ↔ ExponentiatedHull M b (fun i => (b:ℝ) ^ v i) := by
  have B : (1:ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have bp : (0:ℝ) < b := by linarith
  constructor
  · rintro ⟨A,w,hw,⟨k,hk,hzero⟩,hv⟩
    let u (j : Fin 4) : ℝ := if j ∈ A then (b:ℝ)^(w j) else 0
    have he (j : Fin 4) (hj : j ∈ A) (i : Fin 3) :
        u j * (b:ℝ) ^ M i j = (b:ℝ)^(w j + M i j) := by
      simp [u, hj, Real.rpow_add_natCast bp.ne']
    refine ⟨u, ?_, (max4_eq_iff u 1).2 ⟨?_,⟨k,by simp [u,hk,hzero]⟩⟩, ?_⟩
    · intro j
      by_cases hj : j ∈ A <;> simp [u,hj, (Real.rpow_pos_of_pos bp _).le]
    · intro j
      by_cases hj : j ∈ A
      · simpa [u,hj] using (Real.rpow_le_rpow_left_iff B).2 (hw j hj)
      · simp [u,hj]
    · intro i
      apply Eq.symm
      apply (max4_eq_iff (fun j => u j * (b:ℝ)^M i j) _).2
      constructor
      · intro j
        by_cases hj : j ∈ A
        · rw [he _ hj]
          exact (Real.rpow_le_rpow_left_iff B).2 ((hv i).1 j hj)
        · simp [u,hj,(Real.rpow_pos_of_pos bp _).le]
      · obtain ⟨j,hj,att⟩ := (hv i).2
        exact ⟨j,by rw [he _ hj, att]⟩
  · rintro ⟨u,hu,hn,hv⟩
    let A := Finset.univ.filter fun j => 0 < u j
    have hm (j) : j ∈ A ↔ 0 < u j := by simp [A]
    obtain ⟨ule,⟨k,hk⟩⟩ := (max4_eq_iff u 1).1 hn
    have he (j : Fin 4) (hj : j ∈ A) (i : Fin 3) :
        (b:ℝ)^(Real.logb b (u j) + M i j) = u j * (b:ℝ)^M i j := by
      rw [Real.rpow_add_natCast bp.ne', Real.rpow_logb bp B.ne' ((hm _).1 hj)]
    refine ⟨A,fun j => Real.logb b (u j), ?_, ⟨k,(hm _).2 (by rw [hk]; norm_num),
      by change Real.logb b (u k) = 0; rw [hk, Real.logb_one]⟩, ?_⟩
    · intro j _
      exact Real.logb_nonpos B (hu j) (ule j)
    · intro i
      obtain ⟨le,⟨j,hj⟩⟩ := (max4_eq_iff (fun l => u l * (b:ℝ)^M i l) _).1 (hv i).symm
      have pos : 0 < u j := by
        by_contra! h
        have zero := le_antisymm h (hu j)
        change u j * (b:ℝ)^M i j = (b:ℝ)^v i at hj
        rw [zero, zero_mul] at hj
        exact (Real.rpow_pos_of_pos bp (v i)).ne' hj.symm
      refine ⟨fun l hl => (Real.rpow_le_rpow_left_iff B).1 (by rw [he _ hl]; exact le l),
        ⟨j,(hm _).2 pos, ?_⟩⟩
      apply le_antisymm
      · apply (Real.rpow_le_rpow_left_iff B).1
        rw [he _ ((hm _).2 pos), hj]
      · apply (Real.rpow_le_rpow_left_iff B).1
        rw [he _ ((hm _).2 pos), hj]

/-- The weight-normalized counting predicate is exactly membership in the ordinary dilate. -/
theorem inHull_iff_dilate (M : Matrix (Fin 3) (Fin 4) ℕ) (b s : ℕ) (hs : 0 < s)
    (p : ℕ × ℕ × ℕ) : InHull M b s p ↔
    ∃ u, ExponentiatedHull M b u ∧ ∀ i : Fin 3, (![p.1,p.2.1,p.2.2] i : ℝ) = s * u i := by
  have sp : (0:ℝ) < s := by exact_mod_cast hs
  have rs : (0:ℝ) ≤ (s:ℝ)⁻¹ := (inv_pos.mpr sp).le
  constructor
  · rintro ⟨w,hw,hn,hp⟩
    refine ⟨fun i => (s:ℝ)⁻¹ * (![p.1,p.2.1,p.2.2] i : ℝ), ?_, ?_⟩
    · refine ⟨fun j => (s:ℝ)⁻¹*w j, fun j => mul_nonneg rs (hw j), ?_, ?_⟩
      · simp only [← mul_max4 _ _ _ _ _ rs, hn, inv_mul_cancel₀ sp.ne']
      · intro i
        simp only [hp i, mul_max4 _ _ _ _ _ rs, mul_assoc]
    · intro i
      simp only [← mul_assoc, mul_inv_cancel₀ sp.ne', one_mul]
  · rintro ⟨u,⟨w,hw,hn,hu⟩,hp⟩
    refine ⟨fun j => (s:ℝ)*w j, fun j => mul_nonneg sp.le (hw j), ?_, ?_⟩
    · simp only [← mul_max4 _ _ _ _ _ sp.le, hn, mul_one]
    · intro i
      simp only [hp i, hu i, mul_max4 _ _ _ _ _ sp.le, mul_assoc]

/-- Exact correspondence between counted lattice points and the original dilated
coordinatewise exponential image of the max-plus polytope. -/
theorem inHull_iff_scaled_tropical (M : Matrix (Fin 3) (Fin 4) ℕ) (b s : ℕ)
    (hb : 2 ≤ b) (hs : 0 < s) (p : ℕ × ℕ × ℕ) : InHull M b s p ↔
    ∃ v, TropicalHull M v ∧ ∀ i : Fin 3,
      (![p.1,p.2.1,p.2.2] i : ℝ) = s * (b:ℝ)^(v i) := by
  rw [inHull_iff_dilate M b s hs p]
  have B : (1:ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have bp : (0:ℝ) < b := by linarith
  constructor
  · rintro ⟨u,hu,hd⟩
    have pos (i : Fin 3) : 0 < u i := by
      obtain ⟨w,_,hn,hw⟩ := hu
      obtain ⟨_,⟨j,hj⟩⟩ := (max4_eq_iff w 1).1 hn
      have bound := ((max4_eq_iff (fun l => w l * (b:ℝ)^M i l) _).1 (hw i).symm).1 j
      change w j * (b:ℝ)^M i j ≤ u i at bound
      rw [hj, one_mul] at bound
      exact (pow_pos bp _).trans_le bound
    let v (i : Fin 3) := Real.logb b (u i)
    have e (i : Fin 3) : (b:ℝ)^(v i) = u i := Real.rpow_logb bp B.ne' (pos i)
    exact ⟨v, (tropicalHull_iff_exponentiated M b hb v).2 (by simpa only [e] using hu),
      fun i => (hd i).trans (by rw [e])⟩
  · rintro ⟨v,hv,hd⟩
    exact ⟨_, (tropicalHull_iff_exponentiated M b hb v).1 hv, hd⟩

private theorem prefix_hull (b s x y z : ℝ) (hb : 1 ≤ b) (hs : 0 ≤ s) :
    (∃ a c d e : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧
      max4 a c d e = s ∧
      max4 a (b*c) (b*d) (b*e) = x ∧
      max4 a c (b*d) (b*e) = y ∧ max4 a c d (b*e) = z) ↔
      s ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x ≤ b*s := by
  constructor
  · rintro ⟨a,c,d,e,ha,hc,hd,he,rfl,rfl,rfl,rfl⟩
    have grow (u : ℝ) (hu : 0 ≤ u) : u ≤ b*u := by nlinarith only [mul_nonneg (sub_nonneg.mpr hb) hu]
    refine ⟨max4_mono le_rfl le_rfl le_rfl (grow e he),
      max4_mono le_rfl le_rfl (grow d hd) le_rfl,
      max4_mono le_rfl (grow c hc) le_rfl le_rfl, ?_⟩
    rw [mul_max4 _ _ _ _ _ (by linarith)]
    exact max4_mono (grow a ha) le_rfl le_rfl le_rfl
  · rintro ⟨hsz,hzy,hyx,hxb⟩
    have bp : 0 < b := by linarith
    have hx : x/b ≤ s := (div_le_iff₀ bp).2 (by linarith)
    have hy : y/b ≤ s := (div_le_iff₀ bp).2 (by linarith)
    have hz : z/b ≤ s := (div_le_iff₀ bp).2 (by linarith)
    refine ⟨s,x/b,y/b,z/b,hs,div_nonneg (by linarith) bp.le,
      div_nonneg (by linarith) bp.le,div_nonneg (by linarith) bp.le, ?_, ?_, ?_, ?_⟩
    · exact max_eq_left (max_le hx (max_le hy hz))
    all_goals simp only [mul_div_cancel₀ _ bp.ne', max4]
    all_goals apply le_antisymm
    all_goals simp only [max_le_iff, le_max_iff]
    all_goals grind

/-- Slices of the actual hull are rectangles after the middle coordinate is fixed. -/
theorem witness_hull {b s x y z : ℕ} (hb : 2 ≤ b) :
    InHull witness b s (x,y,z) ↔
      b*s ≤ z ∧ z ≤ b*y ∧ b*y ≤ x ∧ x ≤ b*(b*s) := by
  have bp : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have one : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have key := prefix_hull (b:ℝ) s ((x:ℝ)/b) y ((z:ℝ)/b) one (by positivity)
  have rearrange (a c d e : ℝ) :
      max4 (a*b) (c*b^2) (d*b^2) (e*b^2) = b*max4 a (b*c) (b*d) (b*e) ∧
      max4 (a*b) (c*b) (d*b) (e*b^2) = b*max4 a c d (b*e) := by
    rw [mul_max4 _ _ _ _ _ bp.le, mul_max4 _ _ _ _ _ bp.le]
    constructor <;> congr 1 <;> ring
  constructor
  · rintro ⟨w,hw,hwmax,h⟩
    have H0 := h 0
    have H1 := h 1
    have H2 := h 2
    simp [witness] at H0 H1 H2
    have R := rearrange (w 0) (w 1) (w 2) (w 3)
    have val := key.mp ⟨w 0,w 1,w 2,w 3,hw _,hw _,hw _,hw _,hwmax,
      (eq_div_iff bp.ne').2 (by linarith [R.1]),
      by simpa [mul_comm] using H1.symm,
      (eq_div_iff bp.ne').2 (by linarith [R.2])⟩
    obtain ⟨v0,v1,v2,v3⟩ := val
    rw [le_div_iff₀ bp] at v0 v2
    rw [div_le_iff₀ bp] at v1 v3
    exact_mod_cast (show (b:ℝ)*s ≤ z ∧ (z:ℝ) ≤ b*y ∧ (b:ℝ)*y ≤ x ∧
      (x:ℝ) ≤ b*(b*s) by exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩)
  · rintro ⟨h0,h1,h2,h3⟩
    obtain ⟨a,c,d,e,ha,hc,hd,he,hh,hx,hy,hz⟩ := key.mpr (by
      have v0 : (b:ℝ)*s ≤ z := by exact_mod_cast h0
      have v1 : (z:ℝ) ≤ b*y := by exact_mod_cast h1
      have v2 : (b:ℝ)*y ≤ x := by exact_mod_cast h2
      have v3 : (x:ℝ) ≤ b*(b*s) := by exact_mod_cast h3
      exact ⟨(le_div_iff₀ bp).2 (by nlinarith), (div_le_iff₀ bp).2 (by nlinarith),
        (le_div_iff₀ bp).2 (by nlinarith), (div_le_iff₀ bp).2 (by nlinarith)⟩)
    refine ⟨![a,c,d,e], ?_, hh, ?_⟩
    · intro j
      fin_cases j <;> assumption
    · intro i
      have R := rearrange a c d e
      have X := (eq_div_iff bp.ne').1 hx
      have Z := (eq_div_iff bp.ne').1 hz
      fin_cases i <;> simp [witness] <;>
        first | simpa [mul_comm] using hy.symm | nlinarith [R.1, R.2]

private def boxes (b s : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (Finset.range ((b-1)*s+1)).sigma fun j =>
    (Finset.Icc (b*(s+j)) (b*(b*s))) ×ˢ (Finset.Icc (b*s) (b*(s+j)))

private theorem endpoint {b : ℕ} (hb : 2 ≤ b) (s : ℕ) : s + (b-1)*s = b*s := by
  have h : b-1+1 = b := by omega
  calc s + (b-1)*s = (b-1+1)*s := by ring
       _ = _ := by rw [h]

private noncomputable def slice_equiv {b s : ℕ} (hb : 2 ≤ b) :
    {p : ℕ × ℕ × ℕ // InHull witness b s p} ≃ ↥(boxes b s) := by
  have hL := endpoint hb s
  have bp : 0 < b := by omega
  refine {
    toFun := fun ⟨⟨x,y,z⟩,h⟩ => ⟨⟨y-s,x,z⟩, ?_⟩
    invFun := fun ⟨⟨j,x,z⟩,h⟩ => ⟨(x,s+j,z), ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · obtain ⟨hz,hzy,hyx,hx⟩ := (witness_hull hb).mp h
    have sy := Nat.le_of_mul_le_mul_left (hz.trans hzy) bp
    have ys := Nat.le_of_mul_le_mul_left (hyx.trans hx) bp
    have sval : s+(y-s) = y := by omega
    simp only [boxes, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      Finset.mem_Icc, sval]
    exact ⟨by omega,⟨hyx,hx⟩,hz,hzy⟩
  · simp only [boxes, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      Finset.mem_Icc] at h
    exact (witness_hull hb).mpr ⟨h.2.2.1,h.2.2.2,h.2.1.1,h.2.1.2⟩
  · rintro ⟨⟨x,y,z⟩,h⟩
    have H := (witness_hull hb).mp h
    have sy := Nat.le_of_mul_le_mul_left (H.1.trans H.2.1) bp
    apply Subtype.ext
    change (x,s+(y-s),z) = (x,y,z)
    rw [show s+(y-s) = y by omega]
  · rintro ⟨⟨j,x,z⟩,h⟩
    apply Subtype.ext
    change (⟨s+j-s,(x,z)⟩ : Σ _ : ℕ, ℕ × ℕ) = ⟨j,(x,z)⟩
    rw [show s+j-s = j by omega]

/-- The two power sums used in summing the rectangular sections. -/
private theorem moments (L : ℕ) :
    (∑ j ∈ Finset.range (L+1), (j:ℝ)) = L*(L+1)/2 ∧
    (∑ j ∈ Finset.range (L+1), (j:ℝ)^2) = L*(L+1)*(2*L+1)/6 := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ] at *
    constructor <;> nlinarith [ih.1, ih.2]

private theorem slice_sum (b : ℝ) (L : ℕ) :
    (∑ j ∈ Finset.range (L+1), (b*((L:ℝ)-j)+1)*(b*j+1)) =
    b^2*((L:ℝ)^3-L)/6 + b*L*(L+1) + L+1 := by
  calc
    _ = ∑ j ∈ Finset.range (L+1),
        ((b^2*L)*(j:ℝ) - b^2*(j:ℝ)^2 + (b*L+1)) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, (moments L).1, (moments L).2]
      simp
      ring

/-- The exact enumerating polynomial, with the variable being ordinary dilation. -/
noncomputable def ehrhart (b : ℝ) : Polynomial ℝ :=
  C (b^2*(b-1)^3/6)*X^3 + C (b*(b-1)^2)*X^2 +
  C ((b-1)*(1+b-b^2/6))*X + 1

theorem count_is_ehrhart {b : ℕ} (hb : 2 ≤ b) (s : ℕ) :
    (latticeCount witness b s : ℝ) = (ehrhart b).eval (s:ℝ) := by
  have eqcard : latticeCount witness b s = (boxes b s).card := by
    simpa only [latticeCount, Nat.card_eq_fintype_card (α := ↥(boxes b s)),
      Fintype.card_coe] using Nat.card_congr (slice_equiv (s := s) hb)
  rw [eqcard]
  simp only [boxes, Finset.card_sigma, Finset.card_product, Nat.card_Icc, Nat.cast_sum,
    Nat.cast_mul]
  let L := (b-1)*s
  have hL : s+L=b*s := endpoint hb s
  calc
    _ = ∑ j ∈ Finset.range (L+1), ((b:ℝ)*((L:ℝ)-j)+1)*(b*j+1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ L := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hj
      have hy : s+j ≤ b*s := by omega
      have hx := Nat.mul_le_mul_left b hy
      have hz := Nat.mul_le_mul_left b (Nat.le_add_right s j)
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      have hreal : (s:ℝ)+L=b*s := by exact_mod_cast hL
      congr 1
      · nlinarith only [congrArg (fun t : ℝ => (b:ℝ)*t) hreal]
      · ring
    _ = _ := by
      rw [slice_sum]
      dsimp [L, ehrhart]
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      simp
      ring

theorem linear_coefficient (b : ℝ) :
    (ehrhart b).coeff 1 = (-b^3 + 7*b^2 - 6)/6 := by
  simp only [ehrhart, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
  norm_num
  ring

/-- The source specifies the polynomial by its values at all powers of the base. -/
def IsEhrhart (M : Matrix (Fin 3) (Fin 4) ℕ) (b : ℕ) (q : Polynomial ℝ) : Prop :=
  ∀ k : ℕ, q.eval ((b:ℝ)^k) = latticeCount M b (b^k)

theorem ehrhart_unique {b : ℕ} (hb : 2 ≤ b) (q : Polynomial ℝ) :
    IsEhrhart witness b q ↔ q = ehrhart b := by
  have hpoly : IsEhrhart witness b (ehrhart b) := by
    intro k
    simpa using (count_is_ehrhart hb (b^k)).symm
  refine ⟨fun hq => ?_, fun e => e ▸ hpoly⟩
  apply Polynomial.eq_of_infinite_eval_eq
  have hh : (1:ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  apply (Set.infinite_range_of_injective (pow_right_strictMono₀ hh).injective).mono
  rintro _ ⟨k,rfl⟩
  exact (hq k).trans (hpoly k).symm

/-- The logarithm is taken in the varying base, with integer bases tending to infinity. -/
theorem coefficient_growth :
    Tendsto (fun b : ℕ => Real.logb b |(ehrhart b).coeff 1|) atTop (𝓝 3) := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lower : Tendsto (fun b : ℕ => 3 - Real.log 12 / Real.log b) atTop (𝓝 3) := by
    have h := (tendsto_const_nhds (x := Real.log 12)).div_atTop hlog
    simpa using (tendsto_const_nhds (x := (3:ℝ))).sub h
  have bounds : ∀ᶠ b : ℕ in atTop,
      3 - Real.log 12 / Real.log b ≤ Real.logb b |(ehrhart b).coeff 1| ∧
      Real.logb b |(ehrhart b).coeff 1| ≤ 3 := by
    filter_upwards [eventually_ge_atTop 14] with b hb
    have B : (14:ℝ) ≤ b := by exact_mod_cast hb
    have bp : (0:ℝ) < b := by linarith
    have lp : 0 < Real.log b := Real.log_pos (by linarith)
    have A := mul_nonneg (sub_nonneg.mpr B) (sq_nonneg (b:ℝ))
    have lo : (b:ℝ)^3/12 ≤ -((- (b:ℝ)^3+7*b^2-6)/6) := by nlinarith
    have hi : -((- (b:ℝ)^3+7*b^2-6)/6) ≤ (b:ℝ)^3 := by nlinarith [sq_nonneg (b:ℝ)]
    have cub : (0:ℝ) < (b:ℝ)^3/12 := by positivity
    have neg : (- (b:ℝ)^3+7*b^2-6)/6 ≤ 0 := by linarith
    rw [linear_coefficient, abs_of_nonpos neg, Real.logb]
    have ll := Real.log_le_log cub lo
    have lu := Real.log_le_log (cub.trans_le lo) hi
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at ll
    rw [Real.log_pow] at lu
    constructor
    · apply (le_div_iff₀ lp).2
      rw [sub_mul, div_mul_cancel₀ _ lp.ne']
      norm_num at ll ⊢
      linarith
    · apply (div_le_iff₀ lp).2
      simpa using lu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

/-- The dimension-three, four-generator, first-coefficient instance implied by Conjecture 5.14.
The value of the logarithmic limit is unique whenever it exists. -/
def MinorBound : Prop :=
  ∀ (M : Matrix (Fin 3) (Fin 4) ℕ) (q : ℕ → Polynomial ℝ) (g : ℝ),
    (∀ b, 2 ≤ b → IsEhrhart M b (q b)) →
    Tendsto (fun b : ℕ => Real.logb b |(q b).coeff 1|) atTop (𝓝 g) →
    g ≤ minorOne M

theorem conjecture_514_false : ¬ MinorBound := by
  intro h
  have bad := h witness (fun b => ehrhart b) 3
    (fun _ hb => (ehrhart_unique hb _).2 rfl) coefficient_growth
  rw [witness_minor] at bad
  norm_num at bad

#print axioms tropicalHull_iff_exponentiated
#print axioms inHull_iff_dilate
#print axioms inHull_iff_scaled_tropical
#print axioms witness_minor
#print axioms witness_hull
#print axioms count_is_ehrhart
#print axioms linear_coefficient
#print axioms ehrhart_unique
#print axioms coefficient_growth
#print axioms conjecture_514_false

end LohoSchymura514
