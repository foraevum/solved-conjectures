module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Divisibility data of reflexive weighted simplices

The simplex for a list of positive integers `q` has vertices `-q, e₁, ..., e_d`.
The leading barycentric weight one is implicit and is excluded from the support poset.
-/

@[expose] public section

namespace BraunSolus2024

open scoped BigOperators

/-- The sum of the full barycentric weight tuple. -/
def volume (q : List ℕ) : ℕ := 1 + q.sum

def Reflexive (q : List ℕ) : Prop := ∀ w ∈ q, 0 < w ∧ w ∣ volume q

def height (q : List ℕ) (b : ℕ) : ℕ :=
  b - (q.map (fun w => b * w / volume q)).sum

/-- A word in height-one indices with the same index and height as the target. -/
def BoxIDP (q : List ℕ) : Prop :=
  ∀ b < volume q, ∃ l : List ℕ, l.sum = b ∧ l.length = height q b ∧
    ∀ x ∈ l, x < volume q ∧ height q x = 1

/-- The box-point formula for the Ehrhart numerator, in increasing degrees. -/
def hStarCoeff (q : List ℕ) (k : ℕ) : ℕ :=
  ((List.range (volume q)).map (height q)).count k

noncomputable def hStar (q : List ℕ) : Polynomial ℕ :=
  ∑ b ∈ Finset.range (volume q), Polynomial.X ^ height q b

private theorem volume_pos (q : List ℕ) : 0 < volume q := by simp [volume]

abbrev VertexLabel (q : List ℕ) := Option (Fin q.length)

/-- Nonnegative barycentric numerators in the homogenized simplex. -/
abbrev Bary (q : List ℕ) := VertexLabel q → ℕ

def weight (q : List ℕ) : VertexLabel q → ℕ
  | none => 1
  | some i => q.get i

def mass {q : List ℕ} (p : Bary q) : ℕ := ∑ i, p i

def boxPoint (q : List ℕ) (b : ℕ) : Bary q :=
  fun i => b * weight q i % volume q

/-- In Cartesian coordinates the spatial entries are
`(p (some i) - p none * qᵢ) / V`, interpreted in the integers. -/
def IntegralBary (q : List ℕ) (p : Bary q) : Prop :=
  ∀ i, p i % volume q = p none * weight q i % volume q

private theorem sum_get_map (q : List ℕ) (f : ℕ → ℕ) :
    ∑ i : Fin q.length, f (q.get i) = (q.map f).sum := by
  rw [← Fin.sum_ofFn, ← List.ofFn_getElem_eq_map]
  rfl

private theorem sum_weight (q : List ℕ) : ∑ i, weight q i = volume q := by
  simp only [Fintype.sum_option, weight, volume]
  simp

private theorem mass_box (q : List ℕ) (b : ℕ) (hb : b < volume q) :
    mass (boxPoint q b) = volume q * height q b := by
  let V := volume q
  let F := (q.map (fun w => b * w / V)).sum
  have tot : ∑ i, b * weight q i = b * V := by rw [← Finset.mul_sum, sum_weight]
  change b < V at hb
  have floors : ∑ i, b * weight q i / V = F := by
    rw [Fintype.sum_option]
    simp only [weight, mul_one, Nat.div_eq_of_lt hb, zero_add]
    exact sum_get_map q (fun w => b * w / V)
  have cut : mass (boxPoint q b) + V * F = b * V := by
    rw [← floors, Finset.mul_sum]
    change (∑ i, b * weight q i % V) + _ = _
    rw [← Finset.sum_add_distrib]
    simpa only [Nat.mod_add_div] using tot
  change mass _ = V * (b - F)
  rw [Nat.mul_comm b V] at cut
  rw [Nat.mul_sub]
  omega

private theorem integral_box (q : List ℕ) (b : ℕ) (hb : b < volume q) :
    IntegralBary q (boxPoint q b) := by
  intro i
  simp [boxPoint, weight, Nat.mod_eq_of_lt hb]

/-- Every lattice point of the half-open fundamental parallelepiped has a
unique index. In particular, the box enumeration has exactly V elements. -/
theorem integral_box_iff (q : List ℕ) (p : Bary q) :
    (IntegralBary q p ∧ ∀ i, p i < volume q) ↔
      ∃! b : Fin (volume q), boxPoint q b.val = p := by
  constructor
  · rintro ⟨hi, hlt⟩
    refine ⟨⟨p none, hlt none⟩, ?_, ?_⟩
    · funext i
      exact (hi i).symm.trans (Nat.mod_eq_of_lt (hlt i))
    · intro b hb
      have he := congrFun hb none
      apply Fin.ext
      simpa [boxPoint, weight, Nat.mod_eq_of_lt b.isLt] using he
  · rintro ⟨b, rfl, _⟩
    exact ⟨integral_box _ _ b.isLt, fun _ => Nat.mod_lt _ (volume_pos _)⟩

/-- Each box index contributes one monomial at its height. -/
theorem hStar_coeff (q : List ℕ) (k : ℕ) : (hStar q).coeff k = hStarCoeff q k := by
  unfold hStar hStarCoeff
  generalize volume q = n
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, Polynomial.coeff_add, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.count_append, ih]
    by_cases h : height q n = k <;> simp [Polynomial.coeff_X_pow, h, eq_comm]
    exact Ne.symm h

/-- Add nonnegative integral multiples of the homogeneous vertex rays to
a point of the fundamental box. -/
def fromBox (q : List ℕ) (b : Fin (volume q)) (copies : Bary q) : Bary q :=
  fun i => boxPoint q b.val i + volume q * copies i

/-- The unique remainder and vertex multiplicities underlying the Ehrhart
series. Each coordinate is ordinary Euclidean division by V. -/
theorem cone_normal_form (q : List ℕ) (p : Bary q) :
    IntegralBary q p ↔ ∃! t : Fin (volume q) × Bary q, fromBox q t.1 t.2 = p := by
  constructor
  · intro hp
    let b : Fin (volume q) := ⟨p none % volume q, Nat.mod_lt _ (volume_pos q)⟩
    refine ⟨(b, fun i => p i / volume q), ?_, ?_⟩
    · funext i
      change (p none % volume q * weight q i) % volume q + _ = _
      rw [Nat.mod_mul_mod, ← hp i, Nat.mod_add_div]
    · rintro ⟨c,f⟩ he
      apply Prod.ext
      · apply Fin.ext
        have h0 := congrArg (fun v : Bary q => v none % volume q) he
        simpa [fromBox, boxPoint, weight, Nat.mod_eq_of_lt c.isLt, b] using h0
      · funext i
        have hi := congrArg (fun v : Bary q => v i / volume q) he
        have hr : boxPoint q c.val i < volume q := Nat.mod_lt _ (volume_pos q)
        simpa [fromBox, Nat.add_mul_div_left _ _ (volume_pos q), Nat.div_eq_of_lt hr] using hi
  · rintro ⟨⟨b,f⟩, rfl, _⟩ i
    change (boxPoint q b.val i + volume q * f i) % volume q =
      ((boxPoint q b.val none + volume q * f none) * weight q i) % volume q
    simp [boxPoint, weight, Nat.mod_eq_of_lt b.isLt, add_mul, mul_assoc]

theorem fromBox_mass (q : List ℕ) (b : Fin (volume q)) (copies : Bary q) :
    mass (fromBox q b copies) = volume q * (height q b.val + mass copies) := by
  change (∑ i, (boxPoint q b.val i + volume q * copies i)) = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  change mass (boxPoint q b.val) + volume q * mass copies = _
  rw [mass_box _ _ b.isLt, Nat.mul_add]

/-- All terms of the box numerator have degree at most the simplex dimension. -/
theorem height_le_dimension (q : List ℕ) (b : ℕ) (hb : b < volume q) :
    height q b ≤ q.length := by
  have h : mass (boxPoint q b) < ∑ _ : VertexLabel q, volume q :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => Nat.mod_lt _ (volume_pos q))
  rw [mass_box _ _ hb] at h
  have h' : volume q * height q b < volume q * (q.length + 1) := by
    simpa [VertexLabel, Nat.mul_comm] using h
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h')

private theorem mass_list {q : List ℕ} (l : List (Bary q)) :
    mass l.sum = (l.map mass).sum := by
  induction l with
  | nil => simp [mass]
  | cons a l ih => simpa [mass, Finset.sum_add_distrib] using ih

private theorem box_sum_mod (q : List ℕ) (l : List ℕ) (i : VertexLabel q) :
    (l.map (boxPoint q)).sum i % volume q = boxPoint q l.sum i := by
  induction l with
  | nil => simp [boxPoint]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, add_mul, boxPoint] at *
    rw [Nat.add_mod, ih, Nat.mod_mod, ← Nat.add_mod]

/-- Equality of heights forces equality in every barycentric coordinate. -/
theorem box_decomposition (q : List ℕ) (h : BoxIDP q) (b : ℕ) (hb : b < volume q) :
    ∃ l : List (Bary q), l.sum = boxPoint q b ∧ l.length = height q b ∧
      ∀ p ∈ l, IntegralBary q p ∧ mass p = volume q := by
  obtain ⟨word, hs, hl, ha⟩ := h b hb
  let l := word.map (boxPoint q)
  have atom : ∀ p ∈ l, IntegralBary q p ∧ mass p = volume q := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hxV, h1⟩ := ha x hx
    exact ⟨integral_box _ _ hxV, by rw [mass_box _ _ hxV, h1, mul_one]⟩
  have len : l.length = height q b := by simpa [l] using hl
  have ml : l.map mass = List.replicate l.length (volume q) := by
    apply List.eq_replicate_iff.mpr
    exact ⟨List.length_map _, fun v hv => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact (atom _ hp).2⟩
  have same : mass (boxPoint q b) = mass l.sum := by
    rw [mass_list, ml, List.sum_replicate, len, mass_box _ _ hb, smul_eq_mul, Nat.mul_comm]
  have le (i : VertexLabel q) : boxPoint q b i ≤ l.sum i := by
    have hi := box_sum_mod q word i
    rw [hs] at hi
    exact hi ▸ Nat.mod_le _ _
  refine ⟨l, ?_, len, atom⟩
  funext i
  exact ((Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp same i (Finset.mem_univ _)).symm

/-- The submonoid generated by all integral degree-one points. Membership
retains an actual finite list of summands. -/
private def generated (q : List ℕ) : AddSubmonoid (Bary q) where
  carrier := {p | ∃ l : List (Bary q), l.sum = p ∧
    ∀ u ∈ l, IntegralBary q u ∧ mass u = volume q}
  zero_mem' := ⟨[], rfl, by simp⟩
  add_mem' := by
    rintro p r ⟨l, rfl, hl⟩ ⟨m, rfl, hm⟩
    exact ⟨l ++ m, List.sum_append, fun u hu => (List.mem_append.mp hu).elim (hl u) (hm u)⟩

private def ray (q : List ℕ) (i : VertexLabel q) : Bary q :=
  fun j => if i = j then volume q else 0

private theorem ray_mem (q : List ℕ) (i : VertexLabel q) : ray q i ∈ generated q := by
  refine ⟨[ray q i], by simp, ?_⟩
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  constructor
  · intro j
    change (if i = j then volume q else 0) % volume q =
      ((if i = none then volume q else 0) * weight q j) % volume q
    split <;> split <;> simp
  · simp [mass, ray]

/-- Remove the integer parts of all barycentric coefficients. -/
theorem box_generates_cone (q : List ℕ) (h : BoxIDP q) (p : Bary q) (hp : IntegralBary q p) :
    ∃ l : List (Bary q), l.sum = p ∧ ∀ u ∈ l, IntegralBary q u ∧ mass u = volume q := by
  let V := volume q
  let b := p none % V
  obtain ⟨l, hl, _, ha⟩ := box_decomposition q h b (Nat.mod_lt _ (volume_pos q))
  have hbox : boxPoint q b ∈ generated q := ⟨l, hl, ha⟩
  have hsplit : p = boxPoint q b + ∑ i, (p i / V) • ray q i := by
    funext j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, ray, smul_eq_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hr : boxPoint q b j = p j % V := by
      change (p none % V * weight q j) % V = _
      rw [Nat.mod_mul_mod]
      exact (hp j).symm
    rw [hr, Nat.mul_comm, Nat.mod_add_div]
  change p ∈ generated q
  rw [hsplit]
  exact (generated q).add_mem hbox ((generated q).sum_mem fun i _ =>
    (generated q).nsmul_mem (ray_mem q i) _)

abbrev Lattice (q : List ℕ) := Fin q.length → ℤ

/-- Integer numerator of the spatial coordinate at label `i`. -/
def spatialNum (q : List ℕ) (p : Bary q) (i : Fin q.length) : ℤ :=
  (p (some i) : ℤ) - p none * (q.get i : ℤ)

/-- Membership of a lattice point in the dilated simplex, in barycentric
numerators. Dividing each numerator by the positive volume gives its
nonnegative coefficient at the corresponding vertex. -/
def InDilation (q : List ℕ) (k : ℕ) (x : Lattice q) : Prop :=
  ∃ p : Bary q, mass p = k * volume q ∧ ∀ i, spatialNum q p i = volume q * x i

/-- The usual integer decomposition property, quantified over every dilation
and every Cartesian lattice point, including the zero dilation. -/
def IDP (q : List ℕ) : Prop :=
  ∀ k (x : Lattice q), InDilation q k x →
    ∃ l : List (Lattice q), l.length = k ∧ l.sum = x ∧ ∀ y ∈ l, InDilation q 1 y

private theorem integral_iff_dvd (q : List ℕ) (p : Bary q) :
    IntegralBary q p ↔ ∀ i, (volume q : ℤ) ∣ spatialNum q p i := by
  constructor
  · intro h i
    apply Int.modEq_iff_dvd.mp
    change ((p none : ℤ) * (q.get i : ℤ)) % _ = (p (some i) : ℤ) % _
    exact_mod_cast (h (some i)).symm
  · intro h i
    cases i with
    | none => simp [weight]
    | some i =>
      have hm := (Int.modEq_iff_dvd.mpr (h i)).symm
      change (p (some i) : ℤ) % _ = ((p none : ℤ) * (q.get i : ℤ)) % _ at hm
      exact_mod_cast hm

private def cart (q : List ℕ) (p : Bary q) : Lattice q :=
  fun i => spatialNum q p i / volume q

private theorem cart_spec (q : List ℕ) {p : Bary q} (hp : IntegralBary q p) (i) :
    spatialNum q p i = volume q * cart q p i := by
  rw [cart, mul_comm, Int.ediv_mul_cancel ((integral_iff_dvd q p).mp hp i)]

private theorem spatialNum_sum (q : List ℕ) (l : List (Bary q))
    (ha : ∀ u ∈ l, IntegralBary q u) (i) :
    spatialNum q l.sum i = volume q * (l.map (cart q)).sum i := by
  induction l with
  | nil => simp [spatialNum]
  | cons a l ih =>
    have h₁ := cart_spec q (ha a (by simp)) i
    have h₂ := ih (fun u hu => ha u (List.mem_cons_of_mem _ hu))
    simp only [List.sum_cons, List.map_cons, Pi.add_apply, mul_add]
    rw [← h₁, ← h₂]
    simp [spatialNum, add_mul]
    ring

theorem idp_of_box (q : List ℕ) (h : BoxIDP q) : IDP q := by
  rintro k x ⟨p, hk, hx⟩
  have hp := (integral_iff_dvd q p).mpr (fun i => ⟨x i, hx i⟩)
  obtain ⟨l, hl, ha⟩ := box_generates_cone q h p hp
  have ml : l.map mass = List.replicate l.length (volume q) := by
    apply List.eq_replicate_iff.mpr
    exact ⟨List.length_map _, fun v hv => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact (ha _ hu).2⟩
  refine ⟨l.map (cart q), ?_, ?_, ?_⟩
  · rw [List.length_map]
    rw [← hl, mass_list, ml, List.sum_replicate, smul_eq_mul] at hk
    exact Nat.eq_of_mul_eq_mul_right (volume_pos _) hk
  · funext i
    have hc := spatialNum_sum q l (fun u hu => (ha u hu).1) i
    rw [hl, hx] at hc
    exact mul_left_cancel₀ (by exact_mod_cast (volume_pos q).ne') hc.symm
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    exact ⟨u, by simpa using (ha u hu).2, cart_spec q (ha u hu).1⟩

/-- The integer-numerator presentation is equivalent to ordinary nonnegative
barycentric coordinates over any linearly ordered field, in particular the
real numbers. The coefficient at `none` multiplies the negative-weight vertex. -/
theorem inDilation_iff_barycentric {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : List ℕ) (k : ℕ) (x : Lattice q) :
    InDilation q k x ↔ ∃ c : VertexLabel q → K,
      (∀ i, 0 ≤ c i) ∧ (∑ i, c i) = (k : K) ∧
      ∀ i, (x i : K) = c (some i) - c none * (q.get i : K) := by
  let V := volume q
  have hV : 0 < (V : K) := by exact_mod_cast volume_pos q
  constructor
  · rintro ⟨p,hk,hx⟩
    refine ⟨fun i => (p i : K) / V, fun i => div_nonneg (Nat.cast_nonneg _) hV.le, ?_, ?_⟩
    · simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv, ← Nat.cast_sum]
      apply (div_eq_iff hV.ne').mpr
      exact_mod_cast hk
    · intro i
      have hi : (p (some i) : K) - p none * (q.get i : K) = V * (x i : K) := by
        simpa [spatialNum, V] using congrArg (fun z : ℤ => (z : K)) (hx i)
      rw [div_mul_eq_mul_div₀, ← sub_div, hi, mul_div_cancel_left₀ _ hV.ne']
  · rintro ⟨c,hc,hk,hx⟩
    let a : ℤ := k - ∑ i, x i
    have hq : (∑ i : Fin q.length, (q.get i : K)) = (q.sum : K) := by
      exact_mod_cast (show (∑ i : Fin q.length, q.get i) = q.sum by simp)
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hx i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq] at hsum
    rw [Fintype.sum_option] at hk
    have ha : (a : K) = V * c none := by
      dsimp [a,V,volume]
      push_cast at hsum ⊢
      linarith
    let z : VertexLabel q → ℤ
      | none => a
      | some i => V * x i + a * q.get i
    have hz (i) : (z i : K) = V * c i := by
      cases i with
      | none => exact ha
      | some i =>
        change ((V * x i + a * q.get i : ℤ) : K) = _
        push_cast
        rw [ha, hx i]
        ring
    have hnon (i) : 0 ≤ z i := by
      have h' : 0 ≤ (z i : K) := by rw [hz]; exact mul_nonneg hV.le (hc i)
      exact_mod_cast h'
    let p : Bary q := fun i => (z i).toNat
    have hp (i) : (p i : ℤ) = z i := Int.toNat_of_nonneg (hnon i)
    refine ⟨p, ?_, ?_⟩
    · have hpk (i) : (p i : K) = V * c i := by
        rw [← hz i]
        exact_mod_cast hp i
      have hmass : (∑ i, (p i : K)) = (k : K) * V := by
        simp_rw [hpk]
        rw [← Finset.mul_sum, Fintype.sum_option, hk, mul_comm]
      exact_mod_cast hmass
    · intro i
      change (p (some i) : ℤ) - (p none : ℤ) * (q.get i : ℤ) = _
      calc
        _ = z (some i) - z none * (q.get i : ℤ) :=
          congrArg₂ (fun u v : ℤ => u - v * (q.get i : ℤ)) (hp (some i)) (hp none)
        _ = _ := add_sub_cancel_right _ _

/-- The columns are the integral homogeneous coordinates (1, -q) and (1, eᵢ)
of the vertices of the weighted simplex. -/
def liftedVertices (q : List ℕ) :
    Matrix (Unit ⊕ Fin q.length) (Unit ⊕ Fin q.length) ℤ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) (Matrix.of fun _ _ => 1)
    (Matrix.of fun i _ => -(q.get i : ℤ)) 1

/-- The homogeneous determinant is the normalized lattice volume. -/
theorem det_liftedVertices (q : List ℕ) :
    (liftedVertices q).det = (volume q : ℤ) := by
  have hsum : (∑ i : Fin q.length, q.get i) = q.sum := by
    rw [← List.sum_ofFn, List.ofFn_get]
  rw [liftedVertices, Matrix.det_fromBlocks_one₂₂, Matrix.det_unique]
  rw [volume, ← hsum]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq,
    one_mul, Finset.sum_neg_distrib, sub_neg_eq_add, Nat.cast_add, Nat.cast_one, Nat.cast_sum]

/-- Integral affine equivalence of the vertex configurations. The entries of
the translation column and the linear part are integers, the linear part has
determinant ±1, and the last equivalence freely reorders all vertices. -/
def LatticeEquivalent (q r : List ℕ) : Prop :=
  ∃ (e : Fin q.length ≃ Fin r.length)
    (L : Matrix (Fin q.length) (Fin q.length) ℤ)
    (t : Matrix (Fin q.length) Unit ℤ)
    (p : (Unit ⊕ Fin q.length) ≃ (Unit ⊕ Fin r.length)),
    |L.det| = 1 ∧
    Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) 0 t L * liftedVertices q =
      (liftedVertices r).submatrix ((Equiv.refl Unit).sumCongr e) p

theorem volume_eq_of_latticeEquivalent {q r : List ℕ} (h : LatticeEquivalent q r) :
    volume q = volume r := by
  obtain ⟨e, L, t, p, hL, hmap⟩ := h
  have hd := congrArg (fun M : Matrix (Unit ⊕ Fin q.length) (Unit ⊕ Fin q.length) ℤ =>
    |M.det|) hmap
  simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    one_mul, abs_mul, hL, Matrix.abs_det_submatrix_equiv_equiv,
    det_liftedVertices, abs_of_nonneg (Int.natCast_nonneg _)] at hd
  exact_mod_cast hd

/-- The first weight has multiplicity `m+1`; each remaining weight occurs once. -/
def family (m s : ℕ) : List ℕ :=
  let t := 1 + (m+1)*s
  List.replicate (m+1) s ++ [3*t, 8*t, 12*t]

theorem family_volume (m s : ℕ) : volume (family m s) = 24*(1+(m+1)*s) := by
  simp [family, volume]
  ring

private def block (m s : ℕ) := 24*(m+1) + 24/s
private def tailHeight (b : ℕ) := b - b/8 - b/3 - b/2

private theorem block_mul (m s : ℕ) (hs : s=2 ∨ s=4) :
    block m s * s = volume (family m s) := by
  rw [family_volume]
  rcases hs with rfl | rfl <;> simp [block] <;> ring

private theorem family_height (m s b : ℕ) (hs : s=2 ∨ s=4) :
    height (family m s) b = tailHeight b - (m+1)*(b/block m s) := by
  let t := 1+(m+1)*s
  have ht : 0<t := by dsimp [t]; omega
  have hS : b*s / volume (family m s) = b / block m s := by
    rw [← block_mul m s hs]
    exact Nat.mul_div_mul_right _ _ (by omega)
  have htail (u d : ℕ) (hu : 0<u) (hdu : d*u=24) :
      b*(u*t) / volume (family m s) = b/d := by
    rw [family_volume]
    change b*(u*t) / (24*t) = b/d
    rw [← hdu, ← Nat.mul_assoc b, Nat.mul_div_mul_right _ _ ht,
      Nat.mul_div_mul_right _ _ hu]
  have h₃ := htail 3 8 (by decide) (by decide)
  have h₈ := htail 8 3 (by decide) (by decide)
  have h₁₂ := htail 12 2 (by decide) (by decide)
  unfold height
  change b - ((List.replicate (m+1) s ++ [3*t,8*t,12*t]).map _).sum = _
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil,
    List.sum_append_nat, List.sum_replicate_nat, List.sum_cons, List.sum_nil,
    hS, h₃, h₈, h₁₂, tailHeight]
  omega

private theorem tailHeight_period (n r : ℕ) :
    tailHeight (24*n+r) = n + tailHeight r := by
  unfold tailHeight
  omega

private theorem height_at (m s j k w : ℕ) (hs : s=2 ∨ s=4)
    (hr : 24*k+w < block m s) :
    height (family m s) (j*block m s+24*k+w) = k+tailHeight (j*(24/s)+w) := by
  rw [family_height _ _ _ hs]
  have hd : 0 < block m s := by omega
  have hdiv : (j*block m s+24*k+w)/block m s = j := by
    rw [show j*block m s+24*k+w = (24*k+w)+block m s*j by ring,
      Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr, Nat.zero_add]
  rw [hdiv, show j*block m s+24*k+w = 24*((m+1)*j+k)+(j*(24/s)+w) by
    unfold block; ring, tailHeight_period]
  omega

/-- A residue word records the quotient and remainder of each height-one summand. -/
private abbrev ResidueWord := List (ℕ × ℕ)
private def residueWord (s j w : ℕ) : ResidueWord :=
  let rows : List (List ResidueWord) :=
    if s = 2 then
      [[[], [(0,1)], [(0,2)], [(0,3)], [(0,4)], [(0,1), (0,4)], [(0,6)], [(0,1), (0,6)], [(0,8)], [(0,9)], [(0,10)], [(0,1), (0,10)], [(0,12)], [(0,1), (0,12)], [(0,2), (0,12)], [(0,3), (0,12)], [(0,16)], [(0,1), (0,16)], [(0,18)], [(0,1), (0,18)], [(0,2), (0,18)], [(0,3), (0,18)], [(0,4), (0,18)], [(0,1), (0,4), (0,18)]],
       [[(1,0)], [(0,1), (1,0)], [(0,2), (1,0)], [(0,3), (1,0)], [(1,4)], [(0,1), (1,4)], [(1,6)], [(0,1), (1,6)], [(0,2), (1,6)], [(0,3), (1,6)], [(0,4), (1,6)], [(0,1), (0,4), (1,6)], [(1,12)], [(0,1), (1,12)], [(0,2), (1,12)], [(0,3), (1,12)], [(0,4), (1,12)], [(0,1), (0,4), (1,12)], [(0,6), (1,12)], [(0,1), (0,6), (1,12)], [(0,8), (1,12)], [(0,9), (1,12)], [(0,10), (1,12)], [(0,1), (0,10), (1,12)]]]
    else
      [[[], [(0,1)], [(0,2)], [(0,3)], [(0,4)], [(0,1), (0,4)], [(0,6)], [(0,1), (0,6)], [(0,8)], [(0,9)], [(0,10)], [(0,1), (0,10)], [(0,12)], [(0,1), (0,12)], [(0,2), (0,12)], [(0,3), (0,12)], [(0,16)], [(0,1), (0,16)], [(0,18)], [(0,1), (0,18)], [(0,2), (0,18)], [(0,3), (0,18)], [(0,4), (0,18)], [(0,1), (0,4), (0,18)]],
       [[(1,0)], [(0,1), (1,0)], [(1,2)], [(1,3)], [(1,4)], [(0,1), (1,4)], [(1,6)], [(0,1), (1,6)], [(0,2), (1,6)], [(0,3), (1,6)], [(1,10)], [(0,1), (1,10)], [(1,12)], [(0,1), (1,12)], [(0,2), (1,12)], [(0,3), (1,12)], [(0,4), (1,12)], [(0,1), (0,4), (1,12)], [(1,18)], [(0,1), (1,18)], [(0,2), (1,18)], [(0,3), (1,18)], [(0,4), (1,18)], [(0,1), (0,4), (1,18)]],
       [[(2,0)], [(0,1), (2,0)], [(0,2), (2,0)], [(0,3), (2,0)], [(2,4)], [(0,1), (2,4)], [(2,6)], [(0,1), (2,6)], [(0,2), (2,6)], [(0,3), (2,6)], [(0,4), (2,6)], [(0,1), (0,4), (2,6)], [(2,12)], [(0,1), (2,12)], [(0,2), (2,12)], [(0,3), (2,12)], [(0,4), (2,12)], [(0,1), (0,4), (2,12)], [(0,6), (2,12)], [(0,1), (0,6), (2,12)], [(0,8), (2,12)], [(0,9), (2,12)], [(0,10), (2,12)], [(0,1), (0,10), (2,12)]],
       [[(3,0)], [(0,1), (3,0)], [(0,2), (3,0)], [(0,3), (3,0)], [(0,4), (3,0)], [(0,1), (0,4), (3,0)], [(3,6)], [(0,1), (3,6)], [(0,2), (3,6)], [(0,3), (3,6)], [(0,4), (3,6)], [(0,1), (0,4), (3,6)], [(0,6), (3,6)], [(0,1), (0,6), (3,6)], [(0,8), (3,6)], [(0,9), (3,6)], [(0,10), (3,6)], [(0,1), (0,10), (3,6)], [(0,12), (3,6)], [(0,1), (0,12), (3,6)], [(0,2), (0,12), (3,6)], [(0,3), (0,12), (3,6)], [(0,16), (3,6)], [(0,1), (0,16), (3,6)]]]
  (rows[j]?.getD [])[w]?.getD []

private def residueCheck (s j w : ℕ) : Bool :=
  let l := residueWord s j w
  decide ((l.map Prod.fst).sum = j ∧ (l.map Prod.snd).sum = w ∧
    l.length = tailHeight (j*(24/s)+w)) &&
    l.all (fun p => decide (p.1 < s ∧ p.2 < 24 ∧ tailHeight (p.1*(24/s)+p.2)=1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem residueChecks (s j w : ℕ) (hs : s=2 ∨ s=4) (hj : j<s) (hw : w<24) :
    residueCheck s j w = true := by
  rcases hs with rfl | rfl
  · have checked : ∀ i : Fin 2, ∀ r : Fin 24, residueCheck 2 i.val r.val = true := by decide
    exact checked ⟨j,hj⟩ ⟨w,hw⟩
  · have checked : ∀ i : Fin 4, ∀ r : Fin 24, residueCheck 4 i.val r.val = true := by decide
    exact checked ⟨j,hj⟩ ⟨w,hw⟩

private theorem word_sum (d : ℕ) (l : ResidueWord) :
    (l.map (fun p => p.1*d + p.2)).sum =
      (l.map Prod.fst).sum*d + (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem family_idp (m s : ℕ) (hs : s=2 ∨ s=4) : BoxIDP (family m s) := by
  intro b hb
  let d := block m s
  have hd : 24 < d := by
    rcases hs with rfl | rfl <;> simp [d, block] <;> omega
  have hv : d*s = volume (family m s) := block_mul m s hs
  let j := b/d
  let r := b%d
  let k := r/24
  let w := r%24
  have hj : j<s := (Nat.div_lt_iff_lt_mul (by omega : 0<d)).mpr (by rw [Nat.mul_comm, hv]; exact hb)
  have hr : r<d := Nat.mod_lt _ (by omega)
  have hw : w<24 := Nat.mod_lt _ (by decide)
  have hkw : 24*k+w = r := by dsimp [k,w]; omega
  have hb' : j*d+24*k+w = b := by
    rw [Nat.add_assoc, hkw, Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div b d
  let l := residueWord s j w
  have hc := residueChecks s j w hs hj hw
  simp only [residueCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨hi,hrem,hlen⟩,hatoms⟩ := hc
  let lift := fun p : ℕ × ℕ => p.1*d + p.2
  refine ⟨l.map lift ++ List.replicate k 24, ?_, ?_, ?_⟩
  · simp only [List.sum_append_nat, List.sum_replicate_nat]
    change (l.map (fun p => p.1*d+p.2)).sum + k*24 = b
    rw [word_sum]
    change (l.map Prod.fst).sum = j at hi
    change (l.map Prod.snd).sum = w at hrem
    rw [hi,hrem]
    omega
  · simp only [List.length_append, List.length_map, List.length_replicate]
    rw [← hb', height_at m s j k w hs (by simpa only [hkw] using hr)]
    change (residueWord s j w).length + k = _
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hpj,hpw,hph⟩ := hatoms p hp
      have hpD : p.2 < d := by omega
      have hbound : (p.1+1)*d ≤ s*d := Nat.mul_le_mul_right d hpj
      constructor
      · change p.1*d+p.2 < _
        rw [← hv, Nat.mul_comm d s]
        rw [Nat.add_mul, Nat.one_mul] at hbound
        omega
      · simpa [lift, d, hph] using height_at m s p.1 0 p.2 hs (by simpa using hpD)
    · have hx24 : x=24 := (List.mem_replicate.mp hx).2
      subst x
      constructor
      · rw [family_volume]
        rcases hs with rfl | rfl <;> omega
      · simpa [tailHeight] using height_at m s 0 1 0 hs (by simpa using hd)

private theorem sum_spatialNum (q : List ℕ) (p : Bary q) :
    ∑ i, spatialNum q p i = (mass p : ℤ) - (p none : ℤ) * (volume q : ℤ) := by
  have hsum : (∑ i : Fin q.length, q.get i) = q.sum := by
    rw [← List.sum_ofFn, List.ofFn_get]
  rw [volume, ← hsum]
  simp only [spatialNum, Finset.sum_sub_distrib, ← Finset.mul_sum, mass, Fintype.sum_option,
    Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  ring

private theorem bary_ext (q : List ℕ) {p r : Bary q} (hm : mass p = mass r)
    (hs : ∀ i, spatialNum q p i = spatialNum q r i) : p = r := by
  have hh : (∑ i, spatialNum q p i) = ∑ i, spatialNum q r i :=
    Finset.sum_congr rfl (fun i _ => hs i)
  rw [sum_spatialNum, sum_spatialNum, hm] at hh
  have h0 : (p none : ℤ) = r none := by
    apply mul_right_cancel₀ (b := (volume q : ℤ)) (by exact_mod_cast (volume_pos q).ne')
    linarith
  funext i
  cases i with
  | none => exact_mod_cast h0
  | some i =>
    have hi := hs i
    simp only [spatialNum, h0, sub_left_inj] at hi
    exact_mod_cast hi

private theorem lift_summands (q : List ℕ) (ys : List (Lattice q))
    (hy : ∀ y ∈ ys, InDilation q 1 y) :
    ∃ ps : List (Bary q), ps.map (cart q) = ys ∧
      ∀ p ∈ ps, IntegralBary q p ∧ mass p = volume q := by
  induction ys with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons y ys ih =>
    obtain ⟨p, hm, hx⟩ := hy y (by simp)
    have hp := (integral_iff_dvd q p).mpr (fun i => ⟨y i, hx i⟩)
    have hc : cart q p = y := by
      funext i
      apply mul_left_cancel₀ (a := (volume q : ℤ)) (by exact_mod_cast (volume_pos q).ne')
      exact (cart_spec q hp i).symm.trans (hx i)
    obtain ⟨ps, hps, ha⟩ := ih (fun t ht => hy t (List.mem_cons_of_mem _ ht))
    refine ⟨p :: ps, by simp [hc, hps], ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨hp, by simpa using hm⟩
    · exact ha u hu

private theorem eval_list_sum {q : List ℕ} (ps : List (Bary q)) (i : VertexLabel q) :
    (ps.map (fun p => p i)).sum = ps.sum i := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih]

/-- Every Cartesian IDP decomposition of a box point lifts to a carry-free
decomposition of its barycentric numerators by height-one box points. -/
theorem boxIDP_of_idp (q : List ℕ) (h : IDP q) : BoxIDP q := by
  intro b hb
  let r := boxPoint q b
  have hr : IntegralBary q r := integral_box q b hb
  have hm : mass r = volume q * height q b := mass_box q b hb
  obtain ⟨ys, hylen, hys, hy⟩ := h (height q b) (cart q r)
    ⟨r, hm.trans (Nat.mul_comm _ _), cart_spec q hr⟩
  obtain ⟨ps, hps, ha⟩ := lift_summands q ys hy
  have hlen : ps.length = height q b := by simpa [← hps] using hylen
  have hml : ps.map mass = List.replicate ps.length (volume q) := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (ha u hu).2
  have heq : ps.sum = r := by
    apply bary_ext q
    · rw [mass_list, hml, List.sum_replicate, smul_eq_mul, hlen, hm, Nat.mul_comm]
    · intro i
      rw [spatialNum_sum q ps (fun u hu => (ha u hu).1), hps, hys, ← cart_spec q hr i]
  have hsmall (p) (hp : p ∈ ps) (i : VertexLabel q) : p i < volume q := by
    have bound (l : List (Bary q)) (hm : p ∈ l) : p i ≤ l.sum i := by
      induction l with
      | nil => simp at hm
      | cons a l ih =>
        rcases List.mem_cons.mp hm with rfl | hm
        · simp
        · exact (ih hm).trans (Nat.le_add_left _ _)
    have hl := bound ps hp
    rw [heq] at hl
    exact hl.trans_lt (Nat.mod_lt _ (volume_pos q))
  refine ⟨ps.map (fun p => p none), ?_, by simpa using hlen, ?_⟩
  · rw [eval_list_sum, heq]
    simp [r, boxPoint, weight, Nat.mod_eq_of_lt hb]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hbox : boxPoint q (p none) = p := by
      funext i
      exact ((ha p hp).1 i).symm.trans (Nat.mod_eq_of_lt (hsmall p hp i))
    have hd := mass_box q (p none) (hsmall p hp none)
    rw [hbox, (ha p hp).2] at hd
    refine ⟨hsmall p hp none, ?_⟩
    exact Nat.eq_of_mul_eq_mul_left (volume_pos _) (by simpa using hd.symm)

theorem boxIDP_iff_idp (q : List ℕ) : BoxIDP q ↔ IDP q :=
  ⟨idp_of_box q, boxIDP_of_idp q⟩

/-- The increasing support has exactly the three specified strict divisibilities.
The first label has multiplicity a, and the other three each occur once. -/
def FourLabelData (q : List ℕ) (a : ℕ) : Prop :=
  0 < a ∧ ∃ u v w z : ℕ,
    q = List.replicate a u ++ [v,w,z] ∧
    0 < u ∧ u < v ∧ v < w ∧ w < z ∧
    ¬ u ∣ v ∧ u ∣ w ∧ u ∣ z ∧ ¬ v ∣ w ∧ v ∣ z ∧ ¬ w ∣ z

/-- Exact increasing support and aligned positive multiplicities of a weight list. -/
def Realizes (q support counts : List ℕ) : Prop :=
  support.Pairwise (· < ·) ∧ (∀ w ∈ support, 0 < w) ∧
    support.length = counts.length ∧ (∀ a ∈ counts, 0 < a) ∧
    q = (List.zipWith (fun w a => List.replicate a w) support counts).flatten

/-- Strict divisibility on the naturally ordered labels of a support. -/
def StrictDivides (support : List ℕ) (i j : Fin support.length) : Prop :=
  i < j ∧ support[i] ∣ support[j]

/-- The three strict pairs, expressed in one-based labels. -/
def FourEdges (i j : ℕ) : Prop :=
  (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4)

theorem fourLabelData_realizes {q : List ℕ} {a : ℕ} (h : FourLabelData q a) :
    ∃ support : List ℕ, Realizes q support [a,1,1,1] ∧ support.length = 4 ∧
      ∀ i j : Fin support.length, StrictDivides support i j ↔ FourEdges (i.val+1) (j.val+1) := by
  obtain ⟨ha,u,v,w,z,hq,hu,huv,hvw,hwz,h12,h13,h14,h23,h24,h34⟩ := h
  refine ⟨[u,v,w,z], ?_, rfl, ?_⟩
  · refine ⟨?_, ?_, rfl, ?_, ?_⟩
    · simp_all [List.pairwise_cons]; omega
    · simp_all; omega
    · simp_all
    · simpa using hq
  · intro i j
    change Fin 4 at i j
    fin_cases i <;> fin_cases j <;>
      simp [StrictDivides, FourEdges, h12, h13, h14, h23, h24, h34]

theorem family_data (m s : ℕ) (hs : s=2 ∨ s=4) :
    FourLabelData (family m s) (m+1) := by
  let t := 1 + (m+1)*s
  have ht : 0 < t := by dsimp [t]; omega
  refine ⟨by omega, s, 3*t, 8*t, 12*t, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · rcases hs with rfl | rfl <;> dsimp [t] <;> omega
  · omega
  · omega
  · rcases hs with rfl | rfl <;> dsimp [t] <;> omega
  · rcases hs with rfl | rfl <;> omega
  · rcases hs with rfl | rfl <;> omega
  · rw [Nat.mul_dvd_mul_iff_right ht]; decide
  · exact ⟨4, by ring⟩
  · rw [Nat.mul_dvd_mul_iff_right ht]; decide

theorem family_reflexive (m s : ℕ) (hs : s=2 ∨ s=4) :
    Reflexive (family m s) := by
  let t := 1+(m+1)*s
  have ht : 0 < t := by dsimp [t]; omega
  intro w hw
  change w ∈ List.replicate (m+1) s ++ [3*t, 8*t, 12*t] at hw
  simp only [List.mem_append, List.mem_replicate,
    List.mem_cons, List.not_mem_nil, or_false] at hw
  rw [family_volume]
  change 0 < w ∧ w ∣ 24*t
  rcases hw with ⟨_,rfl⟩ | rfl | rfl | rfl
  · rcases hs with rfl | rfl <;> constructor <;> omega
  · exact ⟨by omega, 8, by ring⟩
  · exact ⟨by omega, 3, by ring⟩
  · exact ⟨by omega, 2, by ring⟩

theorem base72_data : FourLabelData [2,9,24,36] 1 := family_data 0 2 (Or.inl rfl)
theorem base120_data : FourLabelData [4,15,40,60] 1 := family_data 0 4 (Or.inr rfl)
theorem base90_data : FourLabelData [5,9,30,45] 1 :=
  ⟨by decide, 5, 9, 30, 45, by decide⟩

theorem base72_reflexive : Reflexive [2,9,24,36] := family_reflexive 0 2 (Or.inl rfl)
theorem base120_reflexive : Reflexive [4,15,40,60] := family_reflexive 0 4 (Or.inr rfl)
theorem base90_reflexive : Reflexive [5,9,30,45] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> decide

theorem base72_idp : BoxIDP [2,9,24,36] := family_idp 0 2 (Or.inl rfl)
theorem base120_idp : BoxIDP [4,15,40,60] := family_idp 0 4 (Or.inr rfl)

private def word90 (b : ℕ) : List ℕ :=
  let words : List (List ℕ) := [
    [],
    [1],
    [2],
    [3],
    [4],
    [4, 1],
    [6],
    [6, 1],
    [6, 2],
    [6, 3],
    [10],
    [10, 1],
    [12],
    [12, 1],
    [12, 2],
    [12, 3],
    [12, 4],
    [12, 4, 1],
    [18],
    [18, 1],
    [20],
    [21],
    [22],
    [22, 1],
    [24],
    [24, 1],
    [24, 2],
    [24, 3],
    [24, 4],
    [24, 4, 1],
    [30],
    [30, 1],
    [30, 2],
    [30, 3],
    [30, 4],
    [30, 4, 1],
    [36],
    [36, 1],
    [36, 2],
    [36, 3],
    [40],
    [40, 1],
    [42],
    [42, 1],
    [42, 2],
    [42, 3],
    [42, 4],
    [42, 4, 1],
    [42, 6],
    [42, 6, 1],
    [40, 10],
    [30, 21],
    [42, 10],
    [42, 10, 1],
    [54],
    [54, 1],
    [54, 2],
    [54, 3],
    [54, 4],
    [54, 4, 1],
    [60],
    [60, 1],
    [60, 2],
    [60, 3],
    [60, 4],
    [60, 4, 1],
    [60, 6],
    [60, 6, 1],
    [60, 6, 2],
    [60, 6, 3],
    [60, 10],
    [60, 10, 1],
    [72],
    [72, 1],
    [72, 2],
    [72, 3],
    [72, 4],
    [72, 4, 1],
    [72, 6],
    [72, 6, 1],
    [60, 20],
    [60, 21],
    [72, 10],
    [72, 10, 1],
    [72, 12],
    [72, 12, 1],
    [72, 12, 2],
    [72, 12, 3],
    [72, 12, 4],
    [72, 12, 4, 1]]
  words[b]?.getD []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem base90_idp : BoxIDP [5,9,30,45] := by
  let q : List ℕ := [5,9,30,45]
  have checked : ∀ b : Fin 90,
      (decide ((word90 b).sum = b.val ∧ (word90 b).length = height q b) &&
      (word90 b).all (fun u => decide (u < volume q ∧ height q u = 1))) = true := by decide
  intro b hb
  have h := checked ⟨b,hb⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨word90 b, h.1.1, h.1.2, h.2⟩

set_option maxRecDepth 8192 in
theorem base72_hstar :
    (List.range 5).map (hStarCoeff [2,9,24,36]) = [1,16,38,16,1] := by decide

set_option maxRecDepth 8192 in
theorem base90_hstar :
    (List.range 5).map (hStarCoeff [5,9,30,45]) = [1,19,50,19,1] := by decide

set_option maxRecDepth 8192 in
theorem base120_hstar :
    (List.range 5).map (hStarCoeff [4,15,40,60]) = [1,26,66,26,1] := by decide

/-- Append m copies of the old normalized volume as a new greatest weight. -/
def appendVolume (q : List ℕ) (m : ℕ) : List ℕ :=
  q ++ List.replicate m (volume q)

theorem appendVolume_volume (q : List ℕ) (m : ℕ) :
    volume (appendVolume q m) = (m+1)*volume q := by
  simp [volume, appendVolume]
  ring

theorem appendVolume_reflexive (q : List ℕ) (m : ℕ) (hr : Reflexive q) :
    Reflexive (appendVolume q m) := by
  intro w hw
  rw [appendVolume_volume]
  rcases List.mem_append.mp hw with h | h
  · exact ⟨(hr w h).1, Nat.dvd_mul_left_of_dvd (hr w h).2 _⟩
  · rw [List.eq_of_mem_replicate h]
    exact ⟨volume_pos q, Nat.dvd_mul_left _ _⟩

private theorem floorSumBound (l : List ℕ) (b v : ℕ) :
    (l.map (fun w => b*w/v)).sum * v ≤ b*l.sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simpa only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add] using
      Nat.add_le_add (Nat.div_mul_le_self (b*w) v) ih

theorem appendVolume_height (q : List ℕ) (m b t : ℕ) (hr : Reflexive q) (ht : t < m+1) :
    height (appendVolume q m) ((m+1)*b+t) = height q b + t := by
  let M := m+1
  let V := volume q
  let B := M*b+t
  have hM : 0 < M := by dsimp [M]; omega
  have hV : 0 < V := volume_pos q
  have quotient : B/M=b := by
    dsimp [B]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt ht, Nat.zero_add]
  have old (w : ℕ) (hw : w ∈ q) : B*w/(M*V)=b*w/V := by
    obtain ⟨d,hd⟩ := (hr w hw).2
    change V = w*d at hd
    rw [show M*V = (M*d)*w by rw [hd]; ring,
      Nat.mul_div_mul_right _ _ (hr w hw).1, show V=d*w by rw [hd]; ring,
      Nat.mul_div_mul_right _ _ (hr w hw).1, ← Nat.div_div_eq_div_mul, quotient]
  have maps : q.map (fun w => B*w/(M*V)) = q.map (fun w => b*w/V) :=
    List.map_congr_left old
  have extra : B*V/(M*V) = b := by rw [Nat.mul_div_mul_right _ _ hV, quotient]
  have bound : (q.map (fun w => b*w/V)).sum ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ hV
    exact le_trans (floorSumBound q b V) (Nat.mul_le_mul_left _ (by dsimp [V,volume]; omega))
  unfold height
  rw [appendVolume_volume]
  change B - (((q ++ List.replicate m V).map (fun w => B*w/(M*V))).sum) =
    b - (q.map (fun w => b*w/V)).sum + t
  simp only [List.map_append, List.map_replicate, List.sum_append_nat,
    List.sum_replicate_nat, maps, extra]
  dsimp [B,M]
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem scaledSum (M : ℕ) (l : List ℕ) :
    (l.map (fun x => M*x)).sum = M*l.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.mul_add]

theorem appendVolume_idp (q : List ℕ) (m : ℕ) (hm : 0 < m)
    (hr : Reflexive q) (hi : BoxIDP q) : BoxIDP (appendVolume q m) := by
  intro B hB
  let M := m+1
  let b := B/M
  let t := B%M
  have hM : 1 < M := by dsimp [M]; omega
  have ht : t < M := Nat.mod_lt _ (by omega)
  have hb : b < volume q := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr
    simpa only [appendVolume_volume, Nat.mul_comm (volume q)] using hB
  have idx : M*b+t=B := by simpa [b,t,Nat.add_comm] using Nat.mod_add_div B M
  obtain ⟨l,hs,hl,ha⟩ := hi b hb
  refine ⟨l.map (fun x => M*x) ++ List.replicate t 1, ?_, ?_, ?_⟩
  · simpa only [List.sum_append_nat, List.sum_replicate_nat, Nat.mul_one, scaledSum, hs] using idx
  · rw [← idx, appendVolume_height _ _ _ _ hr ht]
    simp [hl]
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
      obtain ⟨hbound,hheight⟩ := ha x hx
      refine ⟨?_, ?_⟩
      · rw [appendVolume_volume]
        exact Nat.mul_lt_mul_of_pos_left hbound (by omega : 0 < M)
      · simpa only [Nat.add_zero, hheight] using
          appendVolume_height q m x 0 hr (by omega)
    · rw [List.eq_of_mem_replicate hu]
      constructor
      · rw [appendVolume_volume]
        have bound := Nat.mul_le_mul_left M (volume_pos q)
        simp only [Nat.mul_one] at bound
        change 1 < M*volume q
        omega
      · simpa [height] using appendVolume_height q m 0 1 hr (by omega)

theorem appendVolume_lattice_idp (q : List ℕ) (m : ℕ) (hm : 0 < m)
    (hr : Reflexive q) (hi : IDP q) : IDP (appendVolume q m) :=
  idp_of_box _ (appendVolume_idp q m hm hr (boxIDP_of_idp q hi))

/-- An integral polar vertex dual to the facet opposite `eⱼ`. The coordinate
conditions evaluate the normal at the unit vertices, and the sum evaluates
it at the negative vertex. The remaining facet has normal (1,...,1). -/
def HasIntegralFacetNormal (q : List ℕ) (j : Fin q.length) : Prop :=
  ∃ n : Fin q.length → ℤ, (∀ i, i ≠ j → n i = 1) ∧ n j < 1 ∧
    -(∑ i, (q.get i : ℤ) * n i) = 1

private theorem facet_sum (q : List ℕ) (j : Fin q.length) (n : Fin q.length → ℤ)
    (hn : ∀ i, i ≠ j → n i = 1) :
    (∑ i, (q.get i : ℤ) * n i) = q.sum - (q.get j : ℤ) * (1-n j) := by
  have h (i : Fin q.length) : (q.get i : ℤ) * n i =
      q.get i - (if i = j then (q.get j : ℤ) * (1-n j) else 0) := by
    by_cases hi : i=j
    · subst i; simp; ring
    · simp [hi, hn i hi]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp

/-- The arithmetic reflexivity test is equivalent to integrality of the
facet normals for positive weights. -/
theorem reflexive_iff_integral_normals (q : List ℕ) :
    Reflexive q ↔ (∀ u ∈ q, 0 < u) ∧ ∀ j, HasIntegralFacetNormal q j := by
  constructor
  · intro h
    refine ⟨fun u hu => (h u hu).1, ?_⟩
    intro j
    obtain ⟨c, hc⟩ := (h _ (List.get_mem q j)).2
    have hcpos : 0 < c := by
      by_contra! hz
      have hzero : c = 0 := by omega
      have := volume_pos q
      simp [hzero] at hc
      omega
    let n (i : Fin q.length) : ℤ := if i = j then 1 - (c : ℤ) else 1
    have hn (i) (hi : i ≠ j) : n i = 1 := by simp [n, hi]
    refine ⟨n, hn, by simp [n]; exact_mod_cast hcpos, ?_⟩
    rw [facet_sum q j n hn]
    have hv : (1 : ℤ) + q.sum = (q.get j : ℤ)*c := by exact_mod_cast hc
    rw [show n j = 1 - (c : ℤ) from ite_eq_left rfl, sub_sub_cancel, ← hv]
    ring
  · rintro ⟨hpos,hn⟩ u hu
    refine ⟨hpos _ hu, ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hu
    obtain ⟨n, ho, _, he⟩ := hn j
    rw [facet_sum q j n ho] at he
    apply Int.natCast_dvd_natCast.mp
    refine ⟨1-n j, ?_⟩
    simp only [volume, Nat.cast_add, Nat.cast_one]
    linarith

/-- A realization of the fixed labeled poset in the given ambient dimension. -/
def Realization (q : List ℕ) (a d : ℕ) : Prop :=
  q.length = d ∧ FourLabelData q a ∧ Reflexive q ∧ IDP q

/-- Three distinct realizations of the same non-antichain and multiplicity vector. -/
theorem three_four_dimensional_counterexamples :
    let A := [2,9,24,36]
    let B := [5,9,30,45]
    let C := [4,15,40,60]
    Realization A 1 4 ∧ Realization B 1 4 ∧ Realization C 1 4 ∧
    (volume A, volume B, volume C) = (72,90,120) ∧
    (volume A ≠ volume B ∧ volume A ≠ volume C ∧ volume B ≠ volume C) ∧
    ¬ LatticeEquivalent A B ∧ ¬ LatticeEquivalent A C ∧ ¬ LatticeEquivalent B C := by
  dsimp only
  refine ⟨⟨rfl, base72_data, base72_reflexive, idp_of_box _ base72_idp⟩,
    ⟨rfl, base90_data, base90_reflexive, idp_of_box _ base90_idp⟩,
    ⟨rfl, base120_data, base120_reflexive, idp_of_box _ base120_idp⟩,
    rfl, by decide, ?_, ?_, ?_⟩ <;>
    intro h <;> have hv := volume_eq_of_latticeEquivalent h <;> norm_num [volume] at hv

/-- The same four-label poset and multiplicities (d-3,1,1,1) give different
normalized volumes, and hence inequivalent simplices, in every dimension d ≥ 4. -/
theorem counterexamples_in_every_dimension (d : ℕ) (hd : 4 ≤ d) :
    ∃ q r : List ℕ, Realization q (d-3) d ∧ Realization r (d-3) d ∧
      volume q = 24*(1+2*(d-3)) ∧ volume r = 24*(1+4*(d-3)) ∧
      volume q ≠ volume r ∧ ¬ LatticeEquivalent q r := by
  let m := d-4
  have ha : m+1 = d-3 := by dsimp [m]; omega
  have hr (s : ℕ) (hs : s=2 ∨ s=4) : Realization (family m s) (d-3) d := by
    refine ⟨?_, ha ▸ family_data m s hs, family_reflexive m s hs, idp_of_box _ (family_idp m s hs)⟩
    simp [family, m]
    omega
  have hne : volume (family m 2) ≠ volume (family m 4) := by
    rw [family_volume, family_volume]
    omega
  exact ⟨family m 2, family m 4, hr 2 (.inl rfl), hr 4 (.inr rfl),
    by rw [family_volume, ha, Nat.mul_comm (d-3) 2],
    by rw [family_volume, ha, Nat.mul_comm (d-3) 4], hne,
    fun e => hne (volume_eq_of_latticeEquivalent e)⟩

/-- A prescribed multiplicity vector and strict order on one-based support labels. -/
def PrescribedData (q counts : List ℕ) (order : ℕ → ℕ → Prop) : Prop :=
  ∃ support : List ℕ, Realizes q support counts ∧
    ∀ i j : Fin support.length, StrictDivides support i j ↔ order (i.val+1) (j.val+1)

/-- The prescribed divisibility poset is a non-antichain. -/
theorem fourEdges_nonempty : FourEdges 1 3 := Or.inl ⟨rfl, rfl⟩

/-- Explicit negation of uniqueness in the language of the published conjecture. -/
theorem uniqueness_fails (d : ℕ) (hd : 4 ≤ d) :
    ¬ ∃! q : List ℕ, q.length = d ∧ Reflexive q ∧ IDP q ∧
      PrescribedData q [d-3,1,1,1] FourEdges := by
  obtain ⟨q, r, hq, hr, _, _, hne, _⟩ := counterexamples_in_every_dimension d hd
  have promote {w : List ℕ} (h : Realization w (d-3) d) :
      w.length = d ∧ Reflexive w ∧ IDP w ∧ PrescribedData w [d-3,1,1,1] FourEdges := by
    obtain ⟨hlen, hdata, href, hidp⟩ := h
    obtain ⟨support, hreal, _, horder⟩ := fourLabelData_realizes hdata
    exact ⟨hlen, href, hidp, support, hreal, horder⟩
  rintro ⟨u, _, hu⟩
  exact hne (congrArg volume ((hu q (promote hq)).trans (hu r (promote hr)).symm))

/-! ## Axiom audit -/

#print axioms integral_box_iff
#print axioms hStar_coeff
#print axioms cone_normal_form
#print axioms fromBox_mass
#print axioms height_le_dimension
#print axioms box_decomposition
#print axioms box_generates_cone
#print axioms idp_of_box
#print axioms inDilation_iff_barycentric
#print axioms det_liftedVertices
#print axioms volume_eq_of_latticeEquivalent
#print axioms family_volume
#print axioms family_idp
#print axioms boxIDP_of_idp
#print axioms boxIDP_iff_idp
#print axioms fourLabelData_realizes
#print axioms family_data
#print axioms family_reflexive
#print axioms base72_data
#print axioms base120_data
#print axioms base90_data
#print axioms base72_reflexive
#print axioms base120_reflexive
#print axioms base90_reflexive
#print axioms base72_idp
#print axioms base120_idp
#print axioms base90_idp
#print axioms base72_hstar
#print axioms base90_hstar
#print axioms base120_hstar
#print axioms appendVolume_volume
#print axioms appendVolume_reflexive
#print axioms appendVolume_height
#print axioms appendVolume_idp
#print axioms appendVolume_lattice_idp
#print axioms reflexive_iff_integral_normals
#print axioms three_four_dimensional_counterexamples
#print axioms counterexamples_in_every_dimension
#print axioms fourEdges_nonempty
#print axioms uniqueness_fails

end BraunSolus2024
