module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Normalized Ptolemy transfer for an arc crossing a triangulated polygon with one cut. -/
public noncomputable section

namespace KangLeeLim2026

open Polynomial

/-- The vertices on the far side of the lamination are consecutive after the start vertex. -/
def color (lo hi i : ℕ) : Bool := decide (lo ≤ i ∧ i ≤ hi)

/-- Strict betweenness in the linear order obtained by cutting the cyclic order at the start. -/
def Between (a j b : ℕ) : Prop := a < j ∧ j < b ∨ b < j ∧ j < a

/-- The target-side triangle has endpoints of colors a,b and third vertex of color j. -/
def update {R : Type*} [Semiring R] (q : R) (a b j : Bool) (A B : R) : R :=
  if a = b ∨ j = false then A + B else if a then A + q * B else B + q * A

theorem update_swap {R : Type*} [Semiring R] (q : R) (a b j : Bool) (A B : R) :
    update q b a j B A = update q a b j A B := by
  cases a <;> cases b <;> cases j <;> simp [update, add_comm]

/-- All finite nested chains of crossed edges. At each triangle one old endpoint survives.
    Swapping endpoint order changes no arc. The two sides of the initial triangle have value 1. -/
inductive Strip (lo hi : ℕ) : ℕ → ℕ → ℕ[X] → ℕ[X] → Prop
  | start (a b : ℕ) : Strip lo hi a b 1 1
  | swap {a b A B} : Strip lo hi a b A B → Strip lo hi b a B A
  | step {a b j A B} : Strip lo hi a b A B → Between a j b →
      Strip lo hi a j A (update X (color lo hi a) (color lo hi b) (color lo hi j) A B)

/-- Either endpoint after following a finite strip is an arc variable. -/
def DiskPolynomial (p : ℕ[X]) : Prop :=
  ∃ lo hi a b A, Strip lo hi a b A p

/-- A triangulation behind the first crossed edge. The adjacent triangle splits [a,b]
    at j, leaving independently triangulated intervals [a,j] and [j,b]. -/
inductive Triangulation : ℕ → ℕ → Type
  | side (a : ℕ) : Triangulation a (a+1)
  | triangle {a b} (j : ℕ) (left_lt : a < j) (right_lt : j < b)
      (left : Triangulation a j) (right : Triangulation j b) : Triangulation a b

/-- Evaluate the arc from the starting vertex to t by following the triangles containing t. -/
noncomputable def arcValue (lo hi : ℕ) {a b : ℕ} (T : Triangulation a b)
    (A B : ℕ[X]) (t : ℕ) : ℕ[X] :=
  match T with
  | .side a => if t = a then A else B
  | @Triangulation.triangle a b j _ _ left right =>
    let P := update X (color lo hi a) (color lo hi b) (color lo hi j) A B
    if t ≤ j then arcValue lo hi left A P t else arcValue lo hi right P B t

/-- Every target in every triangulated component yields a strip polynomial. -/
theorem triangulation_arc_is_disk (lo hi : ℕ) {a b : ℕ} (T : Triangulation a b) (t : ℕ) :
    DiskPolynomial (arcValue lo hi T 1 1 t) := by
  suffices h : ∀ A B, Strip lo hi a b A B → DiskPolynomial (arcValue lo hi T A B t) from
    h 1 1 (.start a b)
  induction T with
  | side a =>
    intro A B h
    simp only [arcValue]
    split
    · exact ⟨lo, hi, _, _, _, h.swap⟩
    · exact ⟨lo, hi, _, _, _, h⟩
  | @triangle a b j ha hb _ _ ih₁ ih₂ =>
    intro A B h
    simp only [arcValue]
    split
    · exact ih₁ _ _ (.step h (.inl ⟨ha,hb⟩))
    · have m := (Strip.step h.swap (j := j) (.inr ⟨ha,hb⟩)).swap
      rw [update_swap] at m
      exact ih₂ _ _ m

/-- A differently colored pair of vertices is crossed by the lamination exactly once. -/
def crossing (a b : Bool) : ℕ := if a = b then 0 else 1

/-- The normalized Ptolemy exponents computed from the six cut intersection numbers. -/
theorem update_eq_normalized_ptolemy {R : Type*} [Semiring R] (q A B : R)
    (a b j : Bool) (nonalternating : ¬(a = true ∧ j = false ∧ b = true)) :
    update q a b j A B =
      q ^ ((crossing false j + crossing a b - (crossing false a + crossing j b))/2) * A +
      q ^ ((crossing false j + crossing a b - (crossing false b + crossing a j))/2) * B := by
  cases a <;> cases b <;> cases j <;> simp_all [update, crossing, add_comm]

/-- For an actual interval cut, nested triangles satisfy the nonalternation condition. -/
theorem polygon_exchange {R : Type*} [Semiring R] (q A B : R) (lo hi : ℕ) {a b j : ℕ}
    (h : Between a j b) :
    let c := color lo hi
    update q (c a) (c b) (c j) A B =
      q ^ ((crossing false (c j) + crossing (c a) (c b) -
        (crossing false (c a) + crossing (c j) (c b)))/2) * A +
      q ^ ((crossing false (c j) + crossing (c a) (c b) -
        (crossing false (c b) + crossing (c a) (c j)))/2) * B := by
  apply update_eq_normalized_ptolemy
  simp only [color, decide_eq_true_eq, decide_eq_false_iff_not]
  unfold Between at h
  omega

private def det (z a b : ℂ) : ℝ := z.im * (a.re * b.im - a.im * b.re)

private lemma det_self (z a : ℂ) : det z a a = 0 := by unfold det; ring
private lemma det_add_left (z a b c : ℂ) : det z (a+b) c = det z a c + det z b c := by
  simp [det, Complex.add_re, Complex.add_im]; ring
private lemma det_add_right (z a b c : ℂ) : det z a (b+c) = det z a b + det z a c := by
  simp [det, Complex.add_re, Complex.add_im]; ring
private lemma det_smul_left (z a b : ℂ) (u : ℝ) :
    det z ((u : ℂ)*a) b = u * det z a b := by simp [det]; ring
private lemma det_smul_right (z a b : ℂ) (u : ℝ) :
    det z a ((u : ℂ)*b) = u * det z a b := by simp [det]; ring
private lemma det_turn {a z : ℂ} (ha : a ≠ 0) (hz : z.im ≠ 0) :
    0 < det z a (z*a) := by
  have e : det z a (z*a) = z.im^2 * Complex.normSq a := by
    simp [det, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
  rw [e]
  exact mul_pos (sq_pos_of_ne_zero hz) (Complex.normSq_pos.mpr ha)

/-- Two endpoint values have no vanishing positive linear combination. -/
private def Compatible (a b : ℂ) : Prop := ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 < u+v →
    (u : ℂ)*a + (v : ℂ)*b ≠ 0

private lemma Compatible.swap {a b : ℂ} (h : Compatible a b) : Compatible b a := by
  intro u v hu hv huv
  simpa [add_comm] using h v u hv hu (by linarith)

private lemma Compatible.sum {a b : ℂ} (h : Compatible a b) : a+b ≠ 0 := by
  simpa using h 1 1 (by norm_num) (by norm_num) (by norm_num)

private lemma Compatible.right {a b : ℂ} (h : Compatible a b) : b ≠ 0 := by
  simpa using h 0 1 (by norm_num) (by norm_num) (by norm_num)

private lemma Compatible.advance {a b : ℂ} (h : Compatible a b) : Compatible a (a+b) := by
  intro u v hu hv huv
  have m := h (u+v) v (by linarith) hv (by linarith)
  push_cast at m
  convert m using 1
  ring_nf

/-- At mixed endpoints O and I, I lies in the closed pointed sector spanned by O and zO. -/
private structure Sector (z O I : ℂ) : Prop where
  outside : O ≠ 0
  inside : I ≠ 0
  lower : 0 ≤ det z O I
  upper : 0 ≤ det z I (z*O)

private lemma Sector.compat {z O I : ℂ} (s : Sector z O I) (hz : z.im ≠ 0) :
    Compatible O I ∧ Compatible I (z*O) := by
  have pos := det_turn s.outside hz
  constructor
  · intro u v hu hv huv h
    have E := congrArg (fun x => det z x (z*O)) h
    simp only [det_add_left, det_smul_left] at E
    have hzero : det z 0 (z*O) = 0 := by simp [det]
    rw [hzero] at E
    have vu := mul_nonneg hv s.upper
    have u0 : u = 0 := by
      by_contra hn
      have := mul_pos (lt_of_le_of_ne hu (Ne.symm hn)) pos
      linarith
    subst u
    simp [s.inside] at h
    linarith
  · intro u v hu hv huv h
    have E := congrArg (fun x => det z O x) h
    simp only [det_add_right, det_smul_right] at E
    have hzero : det z O 0 = 0 := by simp [det]
    rw [hzero] at E
    have vu := mul_nonneg hu s.lower
    have v0 : v = 0 := by
      by_contra hn
      have := mul_pos (lt_of_le_of_ne hv (Ne.symm hn)) pos
      linarith
    subst v
    simp [s.inside] at h
    linarith

private lemma Sector.advanceInside {z O I : ℂ} (s : Sector z O I) (hz : z.im ≠ 0) :
    Sector z O (I+z*O) := by
  refine ⟨s.outside, (s.compat hz).2.sum, ?_, ?_⟩
  · rw [det_add_right]
    linarith [s.lower, det_turn s.outside hz]
  · simpa [det_add_left, det_self] using s.upper

private lemma Sector.advanceOutside {z O I : ℂ} (s : Sector z O I) (hz : z.im ≠ 0) :
    Sector z (O+I) I := by
  refine ⟨(s.compat hz).1.sum, s.inside, ?_, ?_⟩
  · simpa [det_add_left, det_self] using s.lower
  · rw [mul_add, det_add_right]
    linarith [s.upper, det_turn s.inside hz]

private def PositiveReal (a : ℂ) := ∃ r : ℝ, 0 < r ∧ a = r

private lemma positive_add {a b : ℂ} (ha : PositiveReal a) (hb : PositiveReal b) :
    PositiveReal (a+b) := by
  obtain ⟨r, hr, rfl⟩ := ha
  obtain ⟨s, hs, rfl⟩ := hb
  exact ⟨r+s, by linarith, by simp⟩

private lemma positive_sector {z a b : ℂ} (ha : PositiveReal a) (hb : PositiveReal b) :
    Sector z a b := by
  obtain ⟨r, hr, rfl⟩ := ha
  obtain ⟨s, hs, rfl⟩ := hb
  refine ⟨by exact_mod_cast hr.ne', by exact_mod_cast hs.ne', by simp [det], ?_⟩
  have E : det z (s : ℂ) (z*(r:ℂ)) = z.im^2*(r*s) := by simp [det]; ring
  rw [E]
  positivity

private def Uniform (lo hi a b : ℕ) : Prop :=
  ∀ i, min a b ≤ i → i ≤ max a b → color lo hi i = color lo hi a

private lemma uniform_swap {lo hi a b : ℕ} (u : Uniform lo hi a b) : Uniform lo hi b a := by
  intro i h₁ h₂
  rw [min_comm] at h₁
  rw [max_comm] at h₂
  exact (u i h₁ h₂).trans (u b (min_le_right ..) (le_max_right ..)).symm

private lemma uniform_sub {lo hi a b j : ℕ} (u : Uniform lo hi a b) (h : Between a j b) :
    Uniform lo hi a j := by
  intro i h₁ h₂
  apply u <;> unfold Between at h <;> omega

private lemma uniform_of_mixed {lo hi a j b : ℕ}
    (h : Between a j b) (hm : color lo hi a ≠ color lo hi b)
    (he : color lo hi j = color lo hi a) : Uniform lo hi a j := by
  intro i h₁ h₂
  unfold color at he hm ⊢
  have agree : (lo ≤ j ∧ j ≤ hi) ↔ (lo ≤ a ∧ a ≤ hi) := decide_eq_decide.mp he
  apply decide_eq_decide.mpr
  by_cases ha : lo ≤ a ∧ a ≤ hi
  · have hj := agree.mpr ha
    exact iff_of_true ⟨(le_min ha.1 hj.1).trans h₁, h₂.trans (max_le ha.2 hj.2)⟩ ha
  · have hb : lo ≤ b ∧ b ≤ hi := by
      by_contra hn
      exact hm (decide_eq_decide.mpr (iff_of_false ha hn))
    have hj : ¬ (lo ≤ j ∧ j ≤ hi) := fun m => ha (agree.mp m)
    refine iff_of_false ?_ ha
    intro mem
    rcases h with ⟨haj, hjb⟩ | ⟨hbj, hja⟩
    · rw [max_eq_right haj.le] at h₂
      exact hj ⟨mem.1.trans h₂, hjb.le.trans hb.2⟩
    · rw [min_eq_right hja.le] at h₁
      exact hj ⟨hb.1.trans hbj.le, h₁.trans mem.2⟩

private inductive Safe (lo hi : ℕ) (z : ℂ) (a b : ℕ) (A B : ℂ) : Prop
  | before (ha : PositiveReal A) (hb : PositiveReal B)
  | after (oneColor : Uniform lo hi a b) (pair : Compatible A B)
  | outIn (ca : color lo hi a = false) (cb : color lo hi b = true) (s : Sector z A B)
  | inOut (ca : color lo hi a = true) (cb : color lo hi b = false) (s : Sector z B A)

private lemma Safe.swap {lo hi a b : ℕ} {z A B : ℂ} (s : Safe lo hi z a b A B) :
    Safe lo hi z b a B A := by
  cases s with
  | before ha hb => exact .before hb ha
  | after u hp => exact .after (uniform_swap u) hp.swap
  | outIn ca cb h => exact .inOut cb ca h
  | inOut ca cb h => exact .outIn cb ca h

private lemma mixed_step {lo hi a b j : ℕ} {z A B : ℂ} (hz : z.im ≠ 0) (h : Between a j b)
    (m : (color lo hi a = false ∧ color lo hi b = true ∧ Sector z A B) ∨
         (color lo hi a = true ∧ color lo hi b = false ∧ Sector z B A)) :
    Safe lo hi z a j A (update z (color lo hi a) (color lo hi b) (color lo hi j) A B) := by
  rcases m with ⟨ca, cb, s⟩ | ⟨ca, cb, s⟩ <;> cases cj : color lo hi j <;> simp [update, ca, cb]
  · exact .after (uniform_of_mixed h (by simp [ca, cb]) (by simp [ca, cj])) (s.compat hz).1.advance
  · exact .outIn ca cj (s.advanceInside hz)
  · simpa [add_comm] using Safe.inOut ca cj (s.advanceOutside hz)
  · exact .after (uniform_of_mixed h (by simp [ca, cb]) (by simp [ca, cj])) (s.compat hz).2.advance

private lemma Safe.step {lo hi a b j : ℕ} {z A B : ℂ} (s : Safe lo hi z a b A B)
    (hz : z.im ≠ 0) (h : Between a j b) :
    Safe lo hi z a j A (update z (color lo hi a) (color lo hi b) (color lo hi j) A B) := by
  cases s with
  | before ha hb =>
    by_cases e : color lo hi a = color lo hi b
    · simpa [update, e] using Safe.before (lo := lo) (hi := hi) (z := z) (a := a) (b := j)
        ha (positive_add ha hb)
    · apply mixed_step hz h
      cases ca : color lo hi a <;> cases cb : color lo hi b <;> simp_all [positive_sector]
  | after u hp =>
    have e := (u b (min_le_right ..) (le_max_right ..)).symm
    simpa [update, e] using Safe.after (z := z) (uniform_sub u h) hp.advance
  | outIn ca cb s => exact mixed_step hz h (.inl ⟨ca, cb, s⟩)
  | inOut ca cb s => exact mixed_step hz h (.inr ⟨ca, cb, s⟩)

private lemma Safe.right {lo hi a b : ℕ} {z A B : ℂ} (h : Safe lo hi z a b A B) : B ≠ 0 := by
  cases h with
  | before _ hb => obtain ⟨r, hr, rfl⟩ := hb; exact_mod_cast hr.ne'
  | after _ h => exact h.right
  | outIn _ _ s => exact s.inside
  | inOut _ _ s => exact s.outside

/-- Complex evaluation of a polynomial with natural coefficients. -/
noncomputable def evaluate (z : ℂ) : ℕ[X] →+* ℂ := eval₂RingHom (Nat.castRingHom ℂ) z

private lemma eval_update (z : ℂ) (a b j : Bool) (A B : ℕ[X]) :
    evaluate z (update X a b j A B) = update z a b j (evaluate z A) (evaluate z B) := by
  cases a <;> cases b <;> cases j <;> simp [update, evaluate]

private lemma strip_safe {lo hi a b A B} (s : Strip lo hi a b A B) (z : ℂ) (hz : z.im ≠ 0) :
    Safe lo hi z a b (evaluate z A) (evaluate z B) := by
  induction s with
  | start => exact .before ⟨1, by norm_num, by simp⟩ ⟨1, by norm_num, by simp⟩
  | swap _ ih => exact ih.swap
  | step _ bet ih => rw [eval_update]; exact ih.step hz bet

/-- Every nonreal complex point is excluded for every finite strip and every one-block cut. -/
theorem disk_nonreal_nonzero {p : ℕ[X]} (hp : DiskPolynomial p) {z : ℂ} (hz : z.im ≠ 0) :
    evaluate z p ≠ 0 := by
  obtain ⟨lo, hi, a, b, A, h⟩ := hp
  exact (strip_safe h z hz).right

private lemma strip_at_zero {lo hi a b A B} (h : Strip lo hi a b A B) :
    0 < A.coeff 0 ∧ 0 < B.coeff 0 := by
  induction h with
  | start => simp
  | swap _ ih => exact ih.symm
  | @step a b j A B _ _ ih =>
    refine ⟨ih.1, ?_⟩
    cases color lo hi a <;> cases color lo hi b <;> cases color lo hi j <;>
      simp [update] <;> omega

theorem disk_constant_positive {p : ℕ[X]} (hp : DiskPolynomial p) : 0 < p.coeff 0 := by
  obtain ⟨lo, hi, a, b, A, h⟩ := hp
  exact (strip_at_zero h).2

private lemma strip_real_pos {lo hi a b A B} (h : Strip lo hi a b A B) (x : ℝ) (hx : 0 ≤ x) :
    0 < (evaluate (x:ℂ) A).re ∧ 0 < (evaluate (x:ℂ) B).re := by
  induction h with
  | start => simp
  | swap _ ih => exact ih.symm
  | @step a b j A B _ _ ih =>
    refine ⟨ih.1, ?_⟩
    rw [eval_update]
    cases color lo hi a <;> cases color lo hi b <;> cases color lo hi j <;>
      simp [update, Complex.mul_re] <;>
      nlinarith [ih.1, ih.2, mul_nonneg hx ih.1.le, mul_nonneg hx ih.2.le]

/-- Every complex zero of a specialized disk variable is a strictly negative real number. -/
theorem disk_roots_negative {p : ℕ[X]} (hp : DiskPolynomial p) {z : ℂ} (h : evaluate z p = 0) :
    z.im = 0 ∧ z.re < 0 := by
  have real : z.im = 0 := by by_contra hn; exact disk_nonreal_nonzero hp hn h
  refine ⟨real, ?_⟩
  by_contra! hn
  have E : (z.re : ℂ) = z := by apply Complex.ext <;> simp [real]
  obtain ⟨lo, hi, a, b, A, H⟩ := hp
  have pos := (strip_real_pos H z.re hn).2
  simp [E, h] at pos

private def realPoly (p : ℕ[X]) := p.map (Nat.castRingHom ℝ)

private lemma map_realPoly (p : ℕ[X]) :
    (realPoly p).map Complex.ofRealHom = p.map (Nat.castRingHom ℂ) := by
  rw [realPoly, map_map, RingHom.eq_natCast' (Complex.ofRealHom.comp (Nat.castRingHom ℝ))]

private lemma disk_factorization {p : ℕ[X]} (hp : DiskPolynomial p) :
    (realPoly p).Splits ∧ ∀ r ∈ (realPoly p).roots, r < 0 := by
  have pne : p ≠ 0 := by
    intro he
    have h := disk_constant_positive hp
    simp_all
  have zeros (z : ℂ) (hz : z ∈ ((realPoly p).map Complex.ofRealHom).roots) :
      z.im = 0 ∧ z.re < 0 := by
    rw [map_realPoly] at hz
    apply disk_roots_negative hp
    exact (mem_roots_map_of_injective (f := Nat.castRingHom ℂ) Nat.cast_injective pne).mp hz
  constructor
  · apply Splits.of_splits_map (f := realPoly p) Complex.ofRealHom (IsAlgClosed.splits _)
    intro z hz
    exact ⟨z.re, Complex.ext rfl (zeros z hz).1.symm⟩
  · intro r hr
    have hm := (IsRoot.def.mp (isRoot_of_mem_roots hr))
    have he : ((realPoly p).map Complex.ofRealHom).eval (Complex.ofRealHom r) = 0 := by
      rw [eval_map_apply, hm, map_zero]
    have hz : evaluate (r:ℂ) p = 0 := by
      rw [map_realPoly, eval_map] at he
      exact he
    exact (disk_roots_negative hp hz).2

/-- The coefficient sequence extended by zero to negative indices. -/
private noncomputable def sequence (p : ℝ[X]) (i : ℤ) : ℝ :=
  if i < 0 then 0 else p.coeff i.toNat

private lemma seq_nat (p : ℝ[X]) (i : ℕ) : sequence p i = p.coeff i := by simp [sequence]

private lemma seq_linear (p : ℝ[X]) (r : ℝ) (i : ℤ) :
    sequence ((X+C r)*p) i = sequence p (i-1) + r * sequence p i := by
  cases i with
  | negSucc i => simp [sequence]
  | ofNat i =>
    cases i with
    | zero => simp [sequence, add_mul]
    | succ i =>
      have hi : ¬ ((i:ℤ) < 0) := by omega
      have hj : ¬ ((i:ℤ) + 1 < 0) := by omega
      simp [sequence, add_mul, coeff_C_mul, coeff_X_mul, hi, hj]

private def OrderedMinors (f : ℤ → ℝ) := ∀ i j, i ≤ j → f i * f (j+1) ≤ f (i+1) * f j

private lemma minors_constant (r : ℝ) : OrderedMinors (sequence (C r)) := by
  intro i j hij
  have delta (k : ℤ) : sequence (C r) k = if k = 0 then r else 0 := by
    cases k with
    | negSucc k => simp [sequence]
    | ofNat k =>
      cases k with
      | zero => simp [sequence]
      | succ k =>
        have hk : (k:ℤ) + 1 ≠ 0 := by omega
        simp [sequence, hk]
  simp only [delta]
  split_ifs <;> first | omega | nlinarith [sq_nonneg r]

private lemma minors_linear {p : ℝ[X]} (h : OrderedMinors (sequence p)) {r : ℝ} (hr : 0 ≤ r) :
    OrderedMinors (sequence ((X+C r)*p)) := by
  intro i j hij
  have a := h i j hij
  have b := h (i-1) (j-1) (by omega)
  by_cases e : i = j
  · subst j; apply le_of_eq; ring
  have c := h i (j-1) (by omega)
  have d := h (i-1) j (by omega)
  simp only [sub_add_cancel] at b c d
  simp only [seq_linear, add_sub_cancel_right]
  have t := mul_le_mul_of_nonneg_left a (sq_nonneg r)
  have u := mul_le_mul_of_nonneg_left (d.trans c) hr
  nlinarith only [t, u, b]

private lemma minors_product (roots : Multiset ℝ) (c : ℝ) (hn : ∀ r ∈ roots, r < 0) :
    OrderedMinors (sequence (C c * (roots.map (fun r => X - C r)).prod)) := by
  induction roots using Multiset.induction_on with
  | empty => simpa using minors_constant c
  | cons r rs ih =>
    have h := minors_linear (ih (fun x hx => hn x (Multiset.mem_cons_of_mem hx)))
      (r := -r) (by linarith [hn r (Multiset.mem_cons_self ..)])
    simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using h

/-- All ordered adjacent coefficient ratios, in cross-multiplied form with no division. -/
theorem disk_coefficient_minors {p : ℕ[X]} (hp : DiskPolynomial p) {i j : ℕ} (hij : i ≤ j) :
    p.coeff i * p.coeff (j+1) ≤ p.coeff (i+1) * p.coeff j := by
  obtain ⟨split, hn⟩ := disk_factorization hp
  have h := minors_product (realPoly p).roots (realPoly p).leadingCoeff hn
  rw [← split.eq_prod_roots] at h
  have m := h i j (by exact_mod_cast hij)
  change sequence (realPoly p) i * sequence (realPoly p) ((j+1 : ℕ):ℤ) ≤
    sequence (realPoly p) ((i+1 : ℕ):ℤ) * sequence (realPoly p) j at m
  simp only [seq_nat, realPoly, coeff_map, Nat.coe_castRingHom] at m
  exact_mod_cast m

/-- Conjecture 1 in the normalized colored-polygon model, at every interior coefficient. -/
theorem disk_log_concave {p : ℕ[X]} (hp : DiskPolynomial p) (i : ℕ) :
    p.coeff i * p.coeff (i+2) ≤ p.coeff (i+1)^2 := by
  simpa [pow_two] using disk_coefficient_minors hp (Nat.le_succ i)

/-- A peak exists, and the coefficients weakly increase to it and weakly decrease afterwards. -/
theorem disk_unimodal {p : ℕ[X]} (hp : DiskPolynomial p) :
    ∃ m ≤ p.natDegree, (∀ k < m, p.coeff k ≤ p.coeff (k+1)) ∧
      ∀ k ≥ m, p.coeff (k+1) ≤ p.coeff k := by
  classical
  have hp0 : p ≠ 0 := by
    intro h
    have pos := disk_constant_positive hp
    simp_all
  have drop : ∃ k, p.coeff (k+1) < p.coeff k := by
    refine ⟨p.natDegree, ?_⟩
    rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), coeff_natDegree]
    exact Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr hp0)
  let m := Nat.find drop
  have hm : p.coeff (m+1) < p.coeff m := Nat.find_spec drop
  refine ⟨m, ?_, ?_, ?_⟩
  · by_contra! he
    rw [coeff_eq_zero_of_natDegree_lt he] at hm
    omega
  · intro k hk
    exact le_of_not_gt (Nat.find_min drop hk)
  · intro k hk
    have h := disk_coefficient_minors hp hk
    exact Nat.le_of_mul_le_mul_left (h.trans (Nat.mul_le_mul_right _ hm.le)) (by omega)

/-- The disk theorem for the normalized variable of an arbitrary target in a triangulated component. -/
theorem disk_cluster_variable_theorem (lo hi : ℕ) {a b : ℕ} (T : Triangulation a b) (t : ℕ) :
    let p := arcValue lo hi T 1 1 t
    (∀ z : ℂ, evaluate z p = 0 → z.im = 0 ∧ z.re < 0) ∧
    (∀ i, p.coeff i * p.coeff (i+2) ≤ p.coeff (i+1)^2) ∧
    ∃ m ≤ p.natDegree, (∀ k < m, p.coeff k ≤ p.coeff (k+1)) ∧
      ∀ k ≥ m, p.coeff (k+1) ≤ p.coeff k := by
  have h := triangulation_arc_is_disk lo hi T t
  exact ⟨fun _ hz => disk_roots_negative h hz, disk_log_concave h, disk_unimodal h⟩

section Matching

variable {R : Type*} [CommSemiring R]

/-- Project a weighted list of fence ideals to the two sums indexed by membership of its last tile. -/
def partitionSums : List (Bool × R) → R × R
  | [] => (0,0)
  | (false,v) :: xs => (v + (partitionSums xs).1, (partitionSums xs).2)
  | (true,v) :: xs => ((partitionSums xs).1, v + (partitionSums xs).2)

/-- Extend an ideal by an adjacent tile. An upward relation forces an included new tile to
    have an included predecessor. A downward relation forces the converse implication. -/
def extensions (up : Bool) (w : R) (t : Bool × R) : List (Bool × R) :=
  (if !up && t.1 then [] else [(false, t.2)]) ++
  (if up && !t.1 then [] else [(true, w*t.2)])

/-- The two-state weighted matching transfer on the fence of snake tiles. -/
def fenceStep (up : Bool) (w : R) (v : R × R) : R × R :=
  if up then (v.1 + v.2, w*v.2) else (v.1, w*(v.1+v.2))

private lemma partitionSums_append (xs ys : List (Bool × R)) :
    partitionSums (xs ++ ys) =
      ((partitionSums xs).1 + (partitionSums ys).1, (partitionSums xs).2 + (partitionSums ys).2) := by
  induction xs with
  | nil => simp [partitionSums]
  | cons x xs ih => rcases x with ⟨b,v⟩; cases b <;> simp [partitionSums, ih, add_assoc]

/-- Summing all admissible extensions gives the transfer, for either fence orientation. -/
theorem matching_transfer (up : Bool) (w : R) (xs : List (Bool × R)) :
    partitionSums (xs.flatMap (extensions up w)) = fenceStep up w (partitionSums xs) := by
  induction xs with
  | nil => cases up <;> simp [partitionSums, fenceStep]
  | cons x xs ih =>
    rcases x with ⟨b,v⟩
    simp only [List.flatMap_cons, partitionSums_append, ih]
    cases up <;> cases b <;> simp [extensions, partitionSums, fenceStep, mul_add, add_comm,
      add_left_comm]

/-- Weighted enumeration of every ideal of a nonempty fence, in order from its first tile. -/
def matchingTerms (first : R) (steps : List (Bool × R)) : List (Bool × R) :=
  steps.foldl (fun xs t => xs.flatMap (extensions t.1 t.2)) [(false,1), (true,first)]

/-- Equality of the full matching partition functions and the iterated two-state recurrence. -/
theorem matching_transfer_word (first : R) (steps : List (Bool × R)) :
    partitionSums (matchingTerms first steps) =
      steps.foldl (fun v t => fenceStep t.1 t.2 v) (1,first) := by
  suffices H : ∀ xs : List (Bool × R),
      partitionSums (steps.foldl (fun ys t => ys.flatMap (extensions t.1 t.2)) xs) =
        steps.foldl (fun v t => fenceStep t.1 t.2 v) (partitionSums xs) by
    simpa [matchingTerms, partitionSums] using H [(false,1),(true,first)]
  induction steps with
  | nil => simp
  | cons x xs ih => intro ys; simp only [List.foldl_cons, ih, matching_transfer]

/-- Scalar continuant with arbitrary initial values. -/
def continuant : List R → R → R → R × R
  | [], a, b => (a,b)
  | c :: cs, a, b => continuant cs b (a+c*b)

/-- Alternating upper and lower shear matrices applied to a column vector, retaining its two
    coordinates in order of update. A run of identical shear steps combines into one coefficient. -/
def alternate : List R → Bool → R → R → R × R
  | [], true, a, b => (a,b)
  | [], false, a, b => (b,a)
  | c::cs, true, a, b => alternate cs false (a+c*b) b
  | c::cs, false, a, b => alternate cs true a (b+c*a)

/-- Repeated shears on the same coordinate combine by summing their weights. -/
theorem shear_run (n : ℕ) (c a b : R) :
    (fun x : R => x+c*b)^[n] a = a+n • (c*b) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih, add_mul, add_assoc]

/-- The continuant of the alternating runs is the shear transfer, with arbitrary boundary values. -/
theorem continuant_transfer (cs : List R) (first : Bool) (a b : R) :
    alternate cs first a b = if first then continuant cs a b else continuant cs b a := by
  induction cs generalizing first a b with
  | nil => cases first <;> rfl
  | cons c cs ih => cases first <;> simp [alternate, continuant, ih]

/-- The two possible mixed-color updates, in outside/inside order, are the upper shear of
    weight one and the lower shear of weight q. -/
theorem mixed_shears (q O I : R) :
    update q false true false O I = O+1*I ∧ update q false true true O I = I+q*O := by
  simp [update]

end Matching


/-- Opposite-side coefficient exponents in normalized Ptolemy, with the start colored 0. -/
def leftPower (a b j : Bool) : ℕ :=
  (crossing false j + crossing a b - (crossing false a + crossing j b))/2

def rightPower (a b j : Bool) : ℕ :=
  (crossing false j + crossing a b - (crossing false b + crossing a j))/2

/-- The shear of the crossed diagonal ab. Its opposite vertices are the next vertex c
    on the inside and the previous vertex d on the outside. -/
def cutShear (a b c d : Bool) : ℤ :=
  ((crossing c b : ℤ) + crossing d a - crossing a c - crossing b d)/2

/-- The two opposite-side crossing patterns have signatures +1 and -1. -/
theorem shear_configurations : ∀ a b c d : Bool, cutShear a b c d =
    if a = c ∧ b = d ∧ a ≠ b then 1 else if a = d ∧ b = c ∧ a ≠ b then -1 else 0 := by decide

private theorem first_shear : ∀ a b j, cutShear a b j false =
    (rightPower a b j : ℤ) - leftPower a b j := by decide

private theorem lower_shear : ∀ a b j k, ¬(a = true ∧ j = false ∧ b = true) →
    cutShear j b k a = (rightPower j b k : ℤ) - leftPower j b k - rightPower a b j := by decide

private theorem upper_shear : ∀ a b j k, ¬(a = true ∧ j = false ∧ b = true) →
    cutShear a j k b = (rightPower a j k : ℤ) - leftPower a j k + leftPower a b j := by decide

private theorem cut_nonalt (lo hi : ℕ) {a b j : ℕ} (ha : a < j) (hb : j < b) :
    ¬(color lo hi a = true ∧ color lo hi j = false ∧ color lo hi b = true) := by
  simp only [color, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- A sequence of crossed triangles, indexed by the endpoints of the current diagonal
    and the third vertex of the current triangle. -/
inductive CrossingPath : ℕ → ℕ → ℕ → Type
  | stop (a b j : ℕ) : CrossingPath a b j
  | lower {a b j k} (left_lt : j < k) (right_lt : k < b) (tail : CrossingPath j b k) :
      CrossingPath a b j
  | upper {a b j k} (left_lt : a < k) (right_lt : k < j) (tail : CrossingPath a j k) :
      CrossingPath a b j

def pathValue {R : Type*} [Semiring R] (q : R) (c : ℕ → Bool) {a b j}
    (p : CrossingPath a b j) (A B : R) : R :=
  let V := update q (c a) (c b) (c j) A B
  match p with
  | .stop .. => V
  | .lower _ _ t => pathValue q c t V B
  | .upper _ _ t => pathValue q c t A V

/-- The orientation of each fence relation and the shear monomial for its new tile. -/
def pathWeights {K : Type*} [Field K] (q : K) (c : ℕ → Bool) {a b j}
    (p : CrossingPath a b j) : List (Bool × K) :=
  match p with
  | .stop .. => []
  | @CrossingPath.lower a b j k _ _ t =>
    (true, q ^ cutShear (c j) (c b) (c k) (c a)) :: pathWeights q c t
  | @CrossingPath.upper a b j k _ _ t =>
    (false, q ^ cutShear (c a) (c j) (c k) (c b)) :: pathWeights q c t

/-- The Laurent shift of the two partial fence sums after the remaining turns. -/
def lastShift (c : ℕ → Bool) {a b j} (p : CrossingPath a b j) (s : ℤ) : ℤ :=
  match p with
  | .stop .. => s
  | @CrossingPath.lower _ b j k _ _ t =>
    lastShift c t (s - leftPower (c j) (c b) (c k))
  | @CrossingPath.upper a b j k _ _ t =>
    lastShift c t (s + leftPower (c a) (c b) (c j) - leftPower (c a) (c j) (c k))

private def frame {K : Type*} [Field K] (q : K) (s : ℤ) (u v : ℕ) (A B : K) : K × K :=
  (q ^ (s + u) * A, q ^ (s + v) * B)

private lemma frame_total {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (s : ℤ) (u v : ℕ) (A B : K) :
    q ^ (s + u) * A + q ^ (s + v) * B = q ^ s * (q ^ u * A + q ^ v * B) := by
  simp [zpow_add₀ hq, mul_add, mul_assoc]

private lemma frame_lower {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {s b : ℤ} {u v un vn : ℕ} {A B : K} (hb : b = (vn:ℤ) - un - v) :
    fenceStep true (q ^ b) (frame q s u v A B) =
      frame q (s-un) un vn (q^u*A + q^v*B) B := by
  apply Prod.ext
  · change q ^ (s + u) * A + q ^ (s + v) * B = q ^ (s-un+un) * (q^u*A + q^v*B)
    rw [sub_add_cancel]
    exact frame_total hq s u v A B
  · change q ^ b * (q ^ (s+v) * B) = q ^ (s-un+vn) * B
    rw [← mul_assoc, ← zpow_add₀ hq, show b + (s+v) = s-un+vn by omega]

private lemma frame_upper {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {s b : ℤ} {u v un vn : ℕ} {A B : K} (hb : b = (vn:ℤ) - un + u) :
    fenceStep false (q ^ b) (frame q s u v A B) =
      frame q (s+u-un) un vn A (q^u*A + q^v*B) := by
  apply Prod.ext
  · change q ^ (s+u) * A = q ^ (s+u-un+un) * A
    rw [sub_add_cancel]
  · change q ^ b * (q ^ (s+u) * A + q ^ (s+v) * B) =
      q ^ (s+u-un+vn) * (q^u*A + q^v*B)
    rw [frame_total hq, ← mul_assoc, ← zpow_add₀ hq, show b+s = s+u-un+vn by omega]

private theorem path_transfer {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (lo hi : ℕ) {a b j : ℕ} (p : CrossingPath a b j) :
    a < j → j < b → ∀ (s : ℤ) (A B : K),
    let c := color lo hi
    let v := (pathWeights q c p).foldl (fun v t => fenceStep t.1 t.2 v)
        (frame q s (leftPower (c a) (c b) (c j)) (rightPower (c a) (c b) (c j)) A B)
    v.1 + v.2 = q ^ lastShift c p s * pathValue q c p A B := by
  induction p with
  | stop a b j =>
    intro ha hb s A B
    dsimp only [pathWeights, pathValue, lastShift, List.foldl_nil, frame]
    rw [update_eq_normalized_ptolemy q A B _ _ _ (cut_nonalt lo hi ha hb)]
    exact frame_total hq s _ _ A B
  | @lower a b j k hj hk tail ih =>
    intro ha hb s A B
    dsimp only [pathWeights, List.foldl_cons, pathValue, lastShift]
    have ok := cut_nonalt lo hi ha hb
    have shift := lower_shear _ _ _ (color lo hi k) ok
    rw [frame_lower hq shift, update_eq_normalized_ptolemy q A B _ _ _ ok]
    exact ih hj hk _ _ _
  | @upper a b j k hj hk tail ih =>
    intro ha hb s A B
    dsimp only [pathWeights, List.foldl_cons, pathValue, lastShift]
    have ok := cut_nonalt lo hi ha hb
    have shift := upper_shear _ _ _ (color lo hi k) ok
    rw [frame_upper hq shift, update_eq_normalized_ptolemy q A B _ _ _ ok]
    exact ih hj hk _ _ _

/-- Evaluation of the full order-ideal sum at the shear of every crossed diagonal. -/
def shearMatchingSum {K : Type*} [Field K] (q : K) (c : ℕ → Bool) {a b j}
    (p : CrossingPath a b j) : K :=
  let v := partitionSums (matchingTerms (q^cutShear (c a) (c b) (c j) false) (pathWeights q c p))
  v.1 + v.2

/-- The weighted fence ideals and the normalized Ptolemy polynomial on the very same strip
    differ by the displayed Laurent monomial, for any cut and any nonzero field evaluation. -/
theorem matching_equals_polygon_path {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (lo hi : ℕ) {a b j : ℕ} (p : CrossingPath a b j) (ha : a < j) (hb : j < b) :
    let c := color lo hi
    shearMatchingSum q c p =
      q ^ lastShift c p (-(leftPower (c a) (c b) (c j) : ℤ)) * pathValue q c p 1 1 := by
  let c := color lo hi
  let u := leftPower (c a) (c b) (c j)
  let v := rightPower (c a) (c b) (c j)
  have init : frame q (-(u:ℤ)) u v 1 1 = (1, q^cutShear (c a) (c b) (c j) false) := by
    apply Prod.ext
    · simp [frame]
    · simp only [frame, mul_one]
      congr 1
      rw [first_shear]
      change -(u:ℤ) + v = (v:ℤ) - u
      omega
  have h := path_transfer hq lo hi p ha hb (-(u:ℤ)) 1 1
  dsimp only at h ⊢
  unfold shearMatchingSum
  rw [matching_transfer_word]
  change ((pathWeights q c p).foldl _ (frame q (-(u:ℤ)) u v 1 1)).1 +
    ((pathWeights q c p).foldl _ (frame q (-(u:ℤ)) u v 1 1)).2 = _ at h
  rw [init] at h
  exact h

private theorem arc_endpoints (lo hi : ℕ) {a b : ℕ} (T : Triangulation a b) :
    ∀ A B, arcValue lo hi T A B a = A ∧ arcValue lo hi T A B b = B := by
  induction T with
  | side a => intro A B; simp [arcValue]
  | @triangle a b j ha hb L R ihL ihR =>
    intro A B
    constructor
    · simpa only [arcValue, ite_eq_left ha.le] using (ihL A _).1
    · simpa only [arcValue, ite_eq_right (not_le_of_gt hb)] using (ihR _ B).2

private theorem arc_path_exists {a b : ℕ} (T : Triangulation a b) (t : ℕ) :
    a < t → t < b → ∃ j, ∃ p : CrossingPath a b j, a < j ∧ j < b ∧
      ∀ lo hi A B, pathValue X (color lo hi) p A B = arcValue lo hi T A B t := by
  induction T with
  | side a => intro ha hb; omega
  | @triangle a b j ha hb L R ihL ihR =>
    intro hat htb
    by_cases eq : t = j
    · subst t
      refine ⟨j, .stop a b j, ha, hb, ?_⟩
      intro lo hi A B
      simpa only [pathValue, arcValue, ite_eq_left (le_refl j)] using
        ((arc_endpoints lo hi L A _).2).symm
    · by_cases ltj : t < j
      · obtain ⟨k, p, hk, hkj, e⟩ := ihL hat ltj
        refine ⟨j, .upper hk hkj p, ha, hb, ?_⟩
        intro lo hi A B
        simpa only [pathValue, arcValue, ite_eq_left ltj.le] using e lo hi A _
      · have hjt : j < t := by omega
        obtain ⟨k, p, hjk, hkb, e⟩ := ihR hjt htb
        refine ⟨j, .lower hjk hkb p, ha, hb, ?_⟩
        intro lo hi A B
        simpa only [pathValue, arcValue, ite_eq_right (not_le_of_gt hjt)] using e lo hi _ B

private theorem path_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : R) (c : ℕ → Bool) {a b j : ℕ} (p : CrossingPath a b j) (A B : R) :
    f (pathValue q c p A B) = pathValue (f q) c p (f A) (f B) := by
  have H (a b j : Bool) (x y : R) :
      f (update q a b j x y) = update (f q) a b j (f x) (f y) := by
    cases a <;> cases b <;> cases j <;> simp [update]
  induction p generalizing A B with
  | stop => exact H _ _ _ A B
  | lower _ _ _ ih => simp only [pathValue, ih, H]
  | upper _ _ _ ih => simp only [pathValue, ih, H]

/-- For any interior target of a triangulated component, a single crossing path works
    simultaneously for every lamination cut and every nonzero field specialization. -/
theorem triangulation_matching_formula {K : Type*} [Field K] {a b t : ℕ}
    (T : Triangulation a b) (ha : a < t) (hb : t < b) :
    ∃ j, ∃ p : CrossingPath a b j, ∀ lo hi (q : K), q ≠ 0 →
      let c := color lo hi
      shearMatchingSum q c p =
        q ^ lastShift c p (-(leftPower (c a) (c b) (c j) : ℤ)) *
          eval₂RingHom (Nat.castRingHom K) q (arcValue lo hi T 1 1 t) := by
  obtain ⟨j, p, haj, hjb, E⟩ := arc_path_exists T t ha hb
  refine ⟨j, p, ?_⟩
  intro lo hi q hq
  dsimp only
  rw [← E lo hi 1 1, path_map]
  simpa using matching_equals_polygon_path hq lo hi p haj hjb

#print axioms shear_configurations
#print axioms matching_equals_polygon_path
#print axioms triangulation_matching_formula

#print axioms disk_cluster_variable_theorem
#print axioms matching_transfer
#print axioms matching_transfer_word
#print axioms continuant_transfer
#print axioms mixed_shears
#print axioms shear_run
#print axioms update_swap
#print axioms polygon_exchange
#print axioms update_eq_normalized_ptolemy
#print axioms triangulation_arc_is_disk
#print axioms disk_nonreal_nonzero
#print axioms disk_constant_positive
#print axioms disk_roots_negative
#print axioms disk_coefficient_minors
#print axioms disk_log_concave
#print axioms disk_unimodal

end KangLeeLim2026

end
