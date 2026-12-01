module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace TamimiArithmetic

/-- Continuants for a tridiagonal matrix with diagonal four and off-diagonal minus one. -/
def U : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 4 * U (n + 1) - U n

private theorem char_three (n : ℕ) :
    (U n : ZMod 3) = -(n : ZMod 3) * (-1) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more n ih ih' =>
    rw [U, Int.cast_sub, Int.cast_mul, ih, ih']
    push_cast
    rw [show (4 : ZMod 3) = -2 by decide]
    ring

private theorem binet {F : Type*} [Field F] (a b : F)
    (ha : a ^ 2 = 4 * a - 1) (hb : b ^ 2 = 4 * b - 1) (n : ℕ) :
    (U n : F) * (a - b) = a ^ n - b ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more n ih ih' =>
    rw [U, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, sub_mul, mul_assoc, ih', ih,
      pow_succ a n, pow_succ b n, pow_add a n 2, pow_add b n 2, ha, hb]
    ring

/-- Vanishing modulo a prime bigger than three is controlled by an order
dividing one of the two neighbors of the prime. -/
private theorem rank_of_apparition (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ d : ℕ, d ≠ 1 ∧ (d ∣ p - 1 ∨ d ∣ p + 1) ∧
      ∀ n, (p : ℤ) ∣ U n ↔ d ∣ n := by
  let _ : Fact p.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  have _ : CharP F p := inferInstanceAs (CharP (AlgebraicClosure (ZMod p)) p)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (3 : F) (n := 2) (by decide)
  have small (k : ℕ) (hk : 0 < k) (hkp : k < p) : (k : F) ≠ 0 :=
    fun e => (Nat.not_dvd_of_pos_of_lt hk hkp) ((CharP.cast_eq_zero_iff F p k).mp e)
  have h2 : (2 : F) ≠ 0 := small 2 (by decide) (by omega)
  have h3 : (3 : F) ≠ 0 := small 3 (by decide) (by omega)
  have hs0 : s ≠ 0 := fun he => h3 (by simpa [he] using hs.symm)
  let a := 2 + s
  let b := 2 - s
  have hab : a * b = 1 := by dsimp [a, b]; linear_combination -hs
  have hb : b ≠ 0 := by intro e; simp [e] at hab
  have ha : a ≠ 0 := by intro e; simp [e] at hab
  have hne : a ≠ b := by
    intro e
    have : (2 : F) * s = 0 := by dsimp [a, b] at e; linear_combination e
    exact (mul_ne_zero h2 hs0) this
  let r := a / b
  have r0 : r ≠ 0 := div_ne_zero ha hb
  have ra : a ^ 2 = 4 * a - 1 := by dsimp [a]; linear_combination hs
  have rb : b ^ 2 = 4 * b - 1 := by dsimp [b]; linear_combination hs
  have zero_iff (n : ℕ) : (p : ℤ) ∣ U n ↔ orderOf r ∣ n := by
    rw [orderOf_dvd_iff_pow_eq_one]
    change (p : ℤ) ∣ U n ↔ (a / b) ^ n = 1
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hb), ← sub_eq_zero, ← binet a b ra rb,
      mul_eq_zero, or_iff_left (sub_ne_zero.mpr hne)]
    exact (CharP.intCast_eq_zero_iff F p _).symm
  have frob : s ^ p = s ∨ s ^ p = -s := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    change (frobenius F p s) ^ 2 = s ^ 2
    rw [← map_pow, hs, map_ofNat]
  have f2 : frobenius F p 2 = 2 := map_ofNat _ _
  have fp : r ^ p = r ∨ r ^ p * r = 1 := by
    change frobenius F p (a / b) = r ∨ frobenius F p (a / b) * r = 1
    change frobenius F p s = s ∨ frobenius F p s = -s at frob
    rcases frob with e | e
    · left
      simp only [r, a, b, map_div₀, map_add, map_sub, f2, e]
    · right
      simp only [r, a, b, map_div₀, map_add, map_sub, f2, e, sub_neg_eq_add, ← sub_eq_add_neg]
      change b / a * (a / b) = 1
      field_simp
  refine ⟨orderOf r, ?_, ?_, zero_iff⟩
  · intro e
    have h := pow_orderOf_eq_one r
    rw [e, pow_one] at h
    exact hne ((div_eq_one_iff_eq hb).mp h)
  · rcases fp with e | e
    · left
      apply orderOf_dvd_of_pow_eq_one
      apply mul_right_cancel₀ r0
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), e]
    · right
      apply orderOf_dvd_of_pow_eq_one
      rwa [pow_succ]

/-- No prime can divide both the apex factor and the continuant in either prime family. -/
theorem prime_coprime {n : ℕ} (hn : 4 ≤ n) (h : n.Prime ∨ (n + 2).Prime) :
    IsCoprime ((n : ℤ) + 2) (U n) := by
  rw [show (n : ℤ) + 2 = (↑(n + 2) : ℤ) by simp, Int.isCoprime_iff_nat_coprime,
    Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro p hp hpn hu
  have hz : (p : ℤ) ∣ U n := (Int.natAbs_dvd_natAbs).mp (by simpa using hu)
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases h with h | h
    · have := h.eq_one_or_self_of_dvd 2 ((Nat.dvd_add_left (dvd_refl 2)).mp hpn)
      omega
    · have := h.eq_one_or_self_of_dvd 2 hpn
      omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hz
    rw [char_three, mul_eq_zero] at hz'
    have hn' : (n : ZMod 3) = 0 := by
      rcases hz' with e | e
      · simpa using e
      · exact False.elim ((pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) e)
    have hpn' := (ZMod.natCast_eq_zero_iff _ 3).mpr hpn
    have bad : (2 : ZMod 3) = 0 := by simpa only [Nat.cast_add, Nat.cast_ofNat, hn', zero_add] using hpn'
    exact (by decide : (2 : ZMod 3) ≠ 0) bad
  have h5 : 5 ≤ p := by
    have := hp.two_le
    have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
    omega
  obtain ⟨d, hd, horder, hziff⟩ := rank_of_apparition p hp h5
  have hdn := (hziff n).mp hz
  have heq : p = n + 2 := by
    rcases h with h | h
    · have ed : d = n := ((Nat.dvd_prime h).mp hdn).resolve_left hd
      subst d
      have hle : n ≤ p + 1 := by
        rcases horder with e | e
        · have := Nat.le_of_dvd (by omega : 0 < p - 1) e
          omega
        · exact Nat.le_of_dvd (by omega) e
      obtain ⟨k, hk⟩ := hpn
      have : k ≤ 1 := by
        by_contra! bad
        have hlarge : p + p ≤ n + 2 := calc
          p + p = p * 2 := by omega
          _ ≤ p * k := Nat.mul_le_mul_left p bad
          _ = n + 2 := hk.symm
        omega
      interval_cases k <;> simp_all
    · exact ((Nat.dvd_prime h).mp hpn).resolve_left hp.ne_one
  subst p
  have hd3 : d ∣ 3 := by
    rcases horder with e | e
    · have e' : d ∣ n + 1 := by simpa using e
      have h1 : d ∣ 1 := (Nat.dvd_add_right hdn).mp e'
      exact dvd_trans h1 (one_dvd _)
    · exact (Nat.dvd_add_right hdn).mp (show d ∣ n + 3 from e)
  have hf := (hziff 3).mpr hd3
  change ((n + 2 : ℕ) : ℤ) ∣ 15 at hf
  have h15 : n + 2 ∣ 3 * 5 := by exact_mod_cast hf
  rcases hp.dvd_mul.mp h15 with e | e
  · have := Nat.le_of_dvd (by decide : 0 < 3) e; omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) e; omega

#print axioms prime_coprime

end TamimiArithmetic

-- Graph presentation

namespace TamimiSandpile

/-! The sink is one apex. The columns of the reduced Laplacian give chip-firing
relations on the other apex and the path vertices. A path with last index
`m` has `m + 1` vertices. Clamping the neighboring indices at the endpoints
cancels one diagonal term there (two for the one-vertex path). -/

abbrev Vertices (m : ℕ) := Option (Fin (m + 1))
abbrev Divisors (m : ℕ) := FreeAddCommGroup (Vertices m)

def pathVertex (m i : ℕ) : Fin (m + 1) := ⟨min i m, by omega⟩

def pathRow {A : Type*} [AddCommGroup A] (f : ℕ → A) (a : A) (i : ℕ) : A :=
  (4 : ℤ) • f i - f (i - 1) - f (i + 1) - a

def apexRow {A : Type*} [AddCommGroup A] (m : ℕ) (f : ℕ → A) (a : A) : A :=
  ((m : ℤ) + 2) • a - ∑ i ∈ Finset.range (m + 1), f i

def firing (m : ℕ) (v : Vertices m) : Divisors m :=
  let f := fun i => FreeAddCommGroup.of (some (pathVertex m i))
  let a : Divisors m := FreeAddCommGroup.of none
  match v with
  | none => apexRow m f a
  | some i => pathRow f a i

def firingLattice (m : ℕ) : AddSubgroup (Divisors m) :=
  AddSubgroup.closure (Set.range (firing m))

/-- The integer cokernel of the reduced Laplacian of the two-apex path join. -/
abbrev SandpileAt (m : ℕ) := Divisors m ⧸ firingLattice m

def gen (m : ℕ) (v : Vertices m) : SandpileAt m :=
  QuotientAddGroup.mk' (firingLattice m) (FreeAddCommGroup.of v)

def apex (m : ℕ) : SandpileAt m := gen m none
def path (m i : ℕ) : SandpileAt m := gen m (some (pathVertex m i))

private theorem map_pathRow {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (f : ℕ → A) (a : A) (i : ℕ) :
    φ (pathRow f a i) = pathRow (fun j => φ (f j)) (φ a) i := by
  simp [pathRow]
private theorem map_apexRow {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (m : ℕ) (f : ℕ → A) (a : A) :
    φ (apexRow m f a) = apexRow m (fun j => φ (f j)) (φ a) := by
  simp [apexRow]

private theorem firing_zero (m : ℕ) (v : Vertices m) :
    QuotientAddGroup.mk' (firingLattice m) (firing m v) = 0 := by
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨v, rfl⟩)

private theorem path_eqn (m i : ℕ) (hi : i ≤ m) : pathRow (path m) (apex m) i = 0 := by
  let j : Fin (m+1) := ⟨i, by omega⟩
  change pathRow (fun j => path m j) (apex m) i = 0
  simpa only [firing, map_pathRow, gen, path, apex, j] using firing_zero m (some j)

private theorem apex_eqn (m : ℕ) : apexRow m (path m) (apex m) = 0 := by
  change apexRow m (fun j => path m j) (apex m) = 0
  simpa only [firing, map_apexRow, gen, path, apex] using firing_zero m none

/-- Elimination coefficients for consecutive path rows. -/
def S : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | i + 2 => 4 * S (i+1) - S i + 1

def delta (m : ℕ) : ℤ := S (m+1) - S m
def lengthFactor (m : ℕ) : ℤ := (m : ℤ) + 3
def border (m : ℕ) : ℤ := (m : ℤ) + 2 + ∑ i ∈ Finset.range (m+1), S i

def value {A : Type*} [AddCommGroup A] (x d : A) (i : ℕ) : A := x - S i • d

private theorem value_row {A : Type*} [AddCommGroup A] (x d : A) (i : ℕ) :
    pathRow (value x d) ((2 : ℤ) • x + d) i = 0 := by
  cases i with
  | zero => simp [pathRow, value, S]; abel
  | succ i =>
    simp only [pathRow, value, Nat.add_one_sub_one, S]
    module

private theorem value_apex {A : Type*} [AddCommGroup A] (m : ℕ) (x d : A) :
    apexRow m (value x d) ((2 : ℤ) • x + d) =
      lengthFactor m • x + border m • d := by
  simp only [apexRow, value, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, ← Finset.sum_smul, lengthFactor, border, ← natCast_zsmul]
  push_cast
  module

private theorem path_value (m i : ℕ) (hi : i ≤ m + 1) :
    path m i = value (path m 0) (apex m - (2 : ℤ) • path m 0) i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp [value, S]
    | succ i =>
      let d := apex m - (2 : ℤ) • path m 0
      have h₁ := path_eqn m i (by omega)
      have h₂ := value_row (path m 0) d i
      have ha : (2 : ℤ) • path m 0 + d = apex m := by dsimp [d]; abel
      rw [ha] at h₂
      simp only [pathRow] at h₁ h₂
      rw [ih i (by omega) (by omega), ih (i-1) (by omega) (by omega)] at h₁
      change path m (i+1) = value (path m 0) d (i+1)
      linear_combination (norm := abel) h₂ - h₁

def first (m : ℕ) := path m 0
def difference (m : ℕ) := apex m - (2 : ℤ) • first m

private theorem triangular (m : ℕ) :
    delta m • difference m = 0 ∧ lengthFactor m • first m + border m • difference m = 0 := by
  have hend : path m (m+1) = path m m := by simp [path, pathVertex]
  rw [path_value m (m+1) (by omega), path_value m m (by omega)] at hend
  have ha : apex m = (2 : ℤ) • first m + difference m := by simp [difference]
  constructor
  · change (S (m+1) - S m) • (apex m - (2 : ℤ) • path m 0) = 0
    simp only [value] at hend
    rw [sub_smul]
    exact sub_eq_zero.mpr (sub_right_inj.mp hend)
  · rw [← value_apex, ← ha]
    unfold apexRow
    have hsum : ∑ i ∈ Finset.range (m+1), value (first m) (difference m) i =
        ∑ i ∈ Finset.range (m+1), path m i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (path_value m i (by have := Finset.mem_range.mp hi; omega)).symm
    rw [hsum]
    exact apex_eqn m

private theorem clamped_value {A : Type*} [AddCommGroup A] {m : ℕ} (x d : A)
    (hd : delta m • d = 0) (i : ℕ) (hi : i ≤ m+1) :
    value x d (min i m) = value x d i := by
  rcases le_or_gt i m with h | h
  · rw [min_eq_left h]
  · have he : i = m+1 := by omega
    subst i
    rw [min_eq_right (by omega)]
    change (S (m+1) - S m) • d = 0 at hd
    rw [sub_smul, sub_eq_zero] at hd
    simp [value, hd]

def assignment {A : Type*} [AddCommGroup A] {m : ℕ} (x d : A) : Vertices m → A
  | none => (2 : ℤ) • x + d
  | some i => value x d i

private theorem assignment_rows {A : Type*} [AddCommGroup A] {m : ℕ} (x d : A)
    (hd : delta m • d = 0) (hx : lengthFactor m • x + border m • d = 0) (v : Vertices m) :
    FreeAddCommGroup.lift (assignment x d) (firing m v) = 0 := by
  cases v with
  | none =>
    simp only [firing, map_apexRow, FreeAddCommGroup.lift_apply_of, assignment, pathVertex]
    unfold apexRow
    have he : ∑ i ∈ Finset.range (m+1), value x d (min i m) =
        ∑ i ∈ Finset.range (m+1), value x d i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact clamped_value x d hd i (by have := Finset.mem_range.mp hi; omega)
    rw [he]
    exact (value_apex m x d).trans hx
  | some i =>
    simp only [firing, map_pathRow, FreeAddCommGroup.lift_apply_of, assignment, pathVertex]
    simp only [pathRow, clamped_value x d hd _ (show i.val ≤ m+1 by omega),
      clamped_value x d hd _ (show i.val - 1 ≤ m+1 by omega),
      clamped_value x d hd _ (show i.val + 1 ≤ m+1 by omega)]
    exact value_row x d i

/-- The row equations give the homomorphism from the sandpile group with
specified values at the two surviving generators. -/
def descend {A : Type*} [AddCommGroup A] {m : ℕ} (x d : A)
    (hd : delta m • d = 0) (hx : lengthFactor m • x + border m • d = 0) :
    SandpileAt m →+ A :=
  QuotientAddGroup.lift (firingLattice m) (FreeAddCommGroup.lift (assignment x d)) <| by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨v, rfl⟩
    exact assignment_rows x d hd hx v

private theorem descend_gen {A : Type*} [AddCommGroup A] {m : ℕ} (x d : A) (hd hx)
    (v : Vertices m) : descend x d hd hx (gen m v) = assignment x d v := by
  simp [descend, gen]

private theorem descend_first {A : Type*} [AddCommGroup A] {m : ℕ} (x d : A) (hd hx) :
    descend x d hd hx (first m) = x := by
  simp [first, path, descend_gen, assignment, pathVertex, value, S]

private theorem descend_difference {A : Type*} [AddCommGroup A] {m : ℕ} (x d : A) (hd hx) :
    descend x d hd hx (difference m) = d := by
  simp [difference, apex, descend_gen, descend_first, assignment]

private theorem hom_ext {A : Type*} [AddCommGroup A] {m : ℕ} (f g : SandpileAt m →+ A)
    (hx : f (first m) = g (first m)) (hd : f (difference m) = g (difference m)) : f = g := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAddCommGroup.lift_ext
  intro v
  change f (gen m v) = g (gen m v)
  cases v with
  | none =>
    have he : gen m none = (2 : ℤ) • first m + difference m := by simp [difference, apex]
    simp [he, hx, hd]
  | some i =>
    have hv : i = pathVertex m i := by ext; simp [pathVertex, min_eq_left (show i.val ≤ m by omega)]
    have he : gen m (some i) = value (first m) (difference m) i := by
      simpa only [first, difference, path, ← hv] using path_value m i (by omega)
    simp [he, value, hx, hd]

/-- Integer multiples of an element annihilated by `n` factor through `ZMod n`. -/
private def torsionHom {A : Type*} [AddCommGroup A] (n : ℕ) (a : A)
    (ha : (n : ℤ) • a = 0) : ZMod n →+ A :=
  ZMod.lift n ⟨zmultiplesHom A a, ha⟩

private theorem torsionHom_int {A : Type*} [AddCommGroup A] (n : ℕ) (a : A) (ha) (k : ℤ) :
    torsionHom n a ha (k : ZMod n) = k • a := by
  exact ZMod.lift_coe _ _ k

private theorem growth (m : ℕ) : 0 ≤ S m ∧ S m < S (m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    change 0 ≤ S (m+1) ∧ S (m+1) < 4 * S (m+1) - S m + 1
    omega

private theorem delta_cast (m : ℕ) : ((delta m).natAbs : ℤ) = delta m := by
  apply Int.natAbs_of_nonneg
  have := growth m
  unfold delta
  omega

abbrev SplitGroup (m : ℕ) := ZMod (m+3) × ZMod (delta m).natAbs

/-- A Bézout change of generators diagonalizes the two remaining relations. -/
@[no_expose] noncomputable def splitEquiv (m : ℕ) (t k : ℤ)
    (hb : border m = lengthFactor m * t + delta m * k) :
    SandpileAt m ≃+ SplitGroup m := by
  let G := SandpileAt m
  let P := SplitGroup m
  let D : P := (0,1)
  let X : P := (1, -(t : ZMod (delta m).natAbs))
  have hL : (lengthFactor m : ZMod (m+3)) = 0 := by
    change (((m : ℤ) + 3 : ℤ) : ZMod (m+3)) = 0
    exact_mod_cast ZMod.natCast_self (m+3)
  have hD : (delta m : ZMod (delta m).natAbs) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    rw [delta_cast]
  have d0 : delta m • D = 0 := by
    apply Prod.ext
    · change delta m • (0 : ZMod (m+3)) = 0
      exact smul_zero ..
    · change delta m • (1 : ZMod (delta m).natAbs) = 0
      simp [zsmul_eq_mul, hD]
  have x0 : lengthFactor m • X + border m • D = 0 := by
    apply Prod.ext
    · change lengthFactor m • (1 : ZMod (m+3)) + border m • 0 = 0
      simp [zsmul_eq_mul, hL]
    · change lengthFactor m • (-(t : ZMod (delta m).natAbs)) + border m • 1 = 0
      simp [zsmul_eq_mul, hb, hD]
  let F : G →+ P := descend X D d0 x0
  have Fd : F (difference m) = D := descend_difference ..
  have Fx : F (first m) = X := descend_first ..
  let y := first m + t • difference m
  have dy : ((m+3 : ℕ) : ℤ) • y = 0 := by
    change lengthFactor m • (first m + t • difference m) = 0
    have hx := (triangular m).2
    rw [hb, add_smul] at hx
    have hz : (delta m * k) • difference m = 0 := by
      rw [mul_comm, mul_smul, (triangular m).1, smul_zero]
    rw [hz, add_zero] at hx
    simpa only [smul_add, mul_smul] using hx
  let hy := torsionHom (m+3) y dy
  let hd := torsionHom (delta m).natAbs (difference m) (by rw [delta_cast]; exact (triangular m).1)
  let B : P →+ G := hy.coprod hd
  have Bint (a b : ℤ) : B ((a : ZMod (m+3)), (b : ZMod (delta m).natAbs)) =
      a • y + b • difference m := by
    change hy (a : ZMod (m+3)) + hd (b : ZMod (delta m).natAbs) = _
    simp only [hy, hd, torsionHom_int]
  have Bx : B X = first m := by
    have h := Bint 1 (-t)
    simpa [X, y] using h
  have Bd : B D = difference m := by
    simpa [D] using Bint 0 1
  have hBF : B.comp F = AddMonoidHom.id G :=
    hom_ext _ _ (by change B (F (first m)) = first m; rw [Fx, Bx])
      (by change B (F (difference m)) = difference m; rw [Fd, Bd])
  refine { F with
    invFun := B
    left_inv := fun g => DFunLike.congr_fun hBF g
    right_inv := ?_ }
  rintro ⟨a,b⟩
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective b
  change F (B _) = _
  rw [Bint]
  simp only [map_add, map_zsmul, y, Fx, Fd]
  apply Prod.ext
  · change a • ((1 : ZMod (m+3)) + t • 0) + b • 0 = _
    simp [zsmul_eq_mul]
  · change a • (-(t : ZMod (delta m).natAbs) + t • 1) + b • 1 = _
    simp [zsmul_eq_mul]

/-- Positive path orders are indexed in the public statement by the number of
vertices, with the last index given by its predecessor. -/
abbrev CriticalGroup (n : ℕ) := SandpileAt (n-1)

/-- The two exceptional reduced Laplacians have noncyclic cokernels. -/
theorem boundary_types :
    Nonempty (CriticalGroup 2 ≃+ ZMod 4 × ZMod 4) ∧
    Nonempty (CriticalGroup 3 ≃+ ZMod 5 × ZMod 15) := by
  exact ⟨⟨splitEquiv 1 1 0 (by decide)⟩, ⟨splitEquiv 2 2 0 (by decide)⟩⟩

theorem boundary_noncyclic :
    ¬ IsAddCyclic (CriticalGroup 2) ∧ ¬ IsAddCyclic (CriticalGroup 3) := by
  obtain ⟨⟨e⟩,⟨f⟩⟩ := boundary_types
  rw [e.isAddCyclic, f.isAddCyclic, AddGroup.isAddCyclic_prod_iff, AddGroup.isAddCyclic_prod_iff]
  simp

theorem delta_eq_U (m : ℕ) : delta m = TamimiArithmetic.U (m+1) := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m ih ih' =>
    rw [TamimiArithmetic.U, ← ih', ← ih]
    unfold delta
    change (4 * S (m+2) - S (m+1) + 1) - S (m+2) =
      4 * (S (m+2) - S (m+1)) - (S (m+1) - S m)
    rw [show S (m+2) = 4*S (m+1)-S m+1 by rfl]
    ring

/-- The group is a product of coprime cyclic factors of orders `n+2` and
`U n` for every eligible path of order at least four. -/
theorem prime_split {n : ℕ} (hn : 4 ≤ n) (h : n.Prime ∨ (n+2).Prime) :
    Nonempty (CriticalGroup n ≃+ ZMod (n+2) × ZMod (TamimiArithmetic.U n).natAbs) := by
  cases n with
  | zero => omega
  | succ m =>
    have hc : IsCoprime (lengthFactor m) (delta m) := by
      rw [delta_eq_U]
      convert TamimiArithmetic.prime_coprime hn h using 1
      simp [lengthFactor]
      ring
    obtain ⟨u,v,huv⟩ := hc
    have hb : border m = lengthFactor m * (u * border m) + delta m * (v * border m) := by
      linear_combination -(border m) * huv
    have e := splitEquiv m (u * border m) (v * border m) hb
    change Nonempty (SandpileAt m ≃+ ZMod (m+3) × ZMod (TamimiArithmetic.U (m+1)).natAbs)
    rw [← delta_eq_U]
    exact ⟨e⟩

/-- Tamimi's prime hypothesis gives a cyclic group of the stated order for
all path orders in the structural range. -/
theorem prime_cyclic_and_order {n : ℕ} (hn : 4 ≤ n) (h : n.Prime ∨ (n+2).Prime) :
    IsAddCyclic (CriticalGroup n) ∧
      Nat.card (CriticalGroup n) = (n + 2) * (TamimiArithmetic.U n).natAbs := by
  obtain ⟨e⟩ := prime_split hn h
  constructor
  · apply e.isAddCyclic.mpr
    apply AddGroup.isAddCyclic_prod_iff.mpr
    refine ⟨inferInstance, inferInstance, ?_⟩
    have hc := Int.isCoprime_iff_nat_coprime.mp (TamimiArithmetic.prime_coprime hn h)
    simpa only [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_add, Int.natAbs_natCast,
      Nat.card_zmod] using hc
  · simpa [Nat.card_prod, Nat.card_zmod] using Nat.card_congr e.toEquiv

/-- In the prime range the Smith form has a single nontrivial cyclic factor. -/
theorem prime_type {n : ℕ} (hn : 4 ≤ n) (h : n.Prime ∨ (n+2).Prime) :
    Nonempty (CriticalGroup n ≃+ ZMod ((n+2) * (TamimiArithmetic.U n).natAbs)) := by
  obtain ⟨hc, horder⟩ := prime_cyclic_and_order hn h
  rw [← horder]
  exact ⟨(zmodAddCyclicAddEquiv hc).symm⟩

theorem one_type : Nonempty (CriticalGroup 1 ≃+ ZMod 3 × ZMod 1) :=
  ⟨splitEquiv 0 0 2 (by decide)⟩

/-- Exact classification under the printed prime hypothesis for positive path orders. -/
theorem cyclic_iff {n : ℕ} (hn : 0 < n) (h : n.Prime ∨ (n+2).Prime) :
    IsAddCyclic (CriticalGroup n) ↔ n ≠ 2 ∧ n ≠ 3 := by
  by_cases h4 : 4 ≤ n
  · exact iff_of_true (prime_cyclic_and_order h4 h).1 ⟨by omega, by omega⟩
  · have hsmall : n ≤ 3 := by omega
    interval_cases n
    · obtain ⟨e⟩ := one_type
      rw [e.isAddCyclic, AddGroup.isAddCyclic_prod_iff]
      simp
      exact ⟨inferInstance, inferInstance⟩
    · simp [boundary_noncyclic.1]
    · simp [boundary_noncyclic.2]

#print axioms splitEquiv
#print axioms delta_eq_U
#print axioms boundary_types
#print axioms boundary_noncyclic
#print axioms prime_split
#print axioms prime_cyclic_and_order
#print axioms prime_type
#print axioms one_type
#print axioms cyclic_iff

end TamimiSandpile
-- General Smith form

namespace TamimiSandpile

/-- A unimodular change of basis gives the two invariant factors of the
triangular presentation when the gcd of its first row divides the second. -/
private noncomputable def generalEquiv (m g Q : ℕ) (l b k u v : ℤ)
    (hL : lengthFactor m = (g : ℤ) * l) (hB : border m = (g : ℤ) * b)
    (hD : delta m = (g : ℤ) * k) (hbez : u*l + v*b = 1)
    (hQ : (Q : ℤ) = l * delta m) :
    SandpileAt m ≃+ ZMod g × ZMod Q := by
  let G := SandpileAt m
  let P := ZMod g × ZMod Q
  let X : P := ((u : ZMod g), (-b : ℤ))
  let T : P := ((v : ZMod g), (l : ZMod Q))
  have hQ0 : ((l * delta m : ℤ) : ZMod Q) = 0 := by rw [← hQ]; simp
  have d0 : delta m • T = 0 := by
    apply Prod.ext
    · change delta m • (v : ZMod g) = 0
      simp [zsmul_eq_mul, hD]
    · change (delta m • (l : ZMod Q)) = 0
      rw [zsmul_eq_mul, mul_comm]
      simpa only [Int.cast_mul] using hQ0
  have x0 : lengthFactor m • X + border m • T = 0 := by
    apply Prod.ext
    · change lengthFactor m • (u : ZMod g) + border m • (v : ZMod g) = 0
      simp [zsmul_eq_mul, hL, hB]
    · change lengthFactor m • ((-b : ℤ) : ZMod Q) + border m • (l : ZMod Q) = 0
      simp only [zsmul_eq_mul, hL, hB, Int.cast_mul, Int.cast_neg]
      ring
  let F : G →+ P := descend X T d0 x0
  have Fx : F (first m) = X := descend_first ..
  have Ft : F (difference m) = T := descend_difference ..
  let E := l • first m + b • difference m
  let H := (-v) • first m + u • difference m
  have hE : (g : ℤ) • E = 0 := by
    simpa only [E, smul_add, ← mul_smul, ← hL, ← hB] using (triangular m).2
  have xb : u • E + (-b) • H = first m := by
    calc
      _ = (u*l + v*b) • first m := by dsimp only [E,H]; module
      _ = _ := by rw [hbez, one_smul]
  have db : v • E + l • H = difference m := by
    calc
      _ = (u*l + v*b) • difference m := by dsimp only [E,H]; module
      _ = _ := by rw [hbez, one_smul]
  have hDE : delta m • E = 0 := by rw [hD, mul_comm, mul_smul, hE, smul_zero]
  have hH : (Q : ℤ) • H = 0 := by
    calc
      _ = delta m • (v • E + l • H) - v • (delta m • E) := by rw [hQ]; module
      _ = 0 := by rw [db, (triangular m).1, hDE, smul_zero, sub_zero]
  let B : P →+ G := (torsionHom g E hE).coprod (torsionHom Q H hH)
  have Bint (a c : ℤ) : B ((a : ZMod g), (c : ZMod Q)) = a • E + c • H :=
    congrArg₂ (· + ·) (torsionHom_int g E hE a) (torsionHom_int Q H hH c)
  have Bx : B X = first m := (Bint u (-b)).trans xb
  have Bt : B T = difference m := (Bint v l).trans db
  have hBF : B.comp F = AddMonoidHom.id G :=
    hom_ext _ _ (by change B (F (first m)) = first m; rw [Fx, Bx])
      (by change B (F (difference m)) = difference m; rw [Ft, Bt])
  have hBezG : (u : ZMod g) * l + (v : ZMod g) * b = 1 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : ZMod g)) hbez
  have hBezQ : (u : ZMod Q) * l + (v : ZMod Q) * b = 1 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : ZMod Q)) hbez
  have FE : F E = ((1 : ZMod g), (0 : ZMod Q)) := by
    simp only [E, map_add, map_zsmul, Fx, Ft]
    apply Prod.ext
    · change l • (u : ZMod g) + b • (v : ZMod g) = 1
      simp only [zsmul_eq_mul]
      linear_combination hBezG
    · change l • ((-b : ℤ) : ZMod Q) + b • (l : ZMod Q) = 0
      simp only [zsmul_eq_mul, Int.cast_neg]
      ring
  have FH : F H = ((0 : ZMod g), (1 : ZMod Q)) := by
    simp only [H, map_add, map_zsmul, Fx, Ft]
    apply Prod.ext
    · change (-v) • (u : ZMod g) + u • (v : ZMod g) = 0
      simp only [zsmul_eq_mul, Int.cast_neg]
      ring
    · change (-v) • ((-b : ℤ) : ZMod Q) + u • (l : ZMod Q) = 1
      simp only [zsmul_eq_mul, Int.cast_neg]
      linear_combination hBezQ
  refine { F with
    invFun := B
    left_inv := fun z => DFunLike.congr_fun hBF z
    right_inv := ?_ }
  rintro ⟨a,c⟩
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨c,rfl⟩ := ZMod.intCast_surjective c
  change F (B _) = _
  rw [Bint, map_add, map_zsmul, map_zsmul, FE, FH]
  apply Prod.ext
  · change a • (1 : ZMod g) + c • (0 : ZMod g) = (a : ZMod g)
    simp [zsmul_eq_mul]
  · change a • (0 : ZMod Q) + c • (1 : ZMod Q) = (c : ZMod Q)
    simp [zsmul_eq_mul]

/-- The sum of the eliminated path coordinates is a half-sum of the two
diagonal entries of the remaining presentation. -/
theorem twice_border (m : ℕ) : 2 * border m = lengthFactor m + delta m := by
  induction m with
  | zero => decide
  | succ m ih =>
    unfold border lengthFactor delta at ih ⊢
    rw [Finset.sum_range_succ]
    change _ = _ + ((4 * S (m + 1) - S m + 1) - S (m + 1))
    push_cast
    linear_combination ih

/-- The final two Smith entries, including a unit entry if one is trivial. -/
def invariantFactors (n : ℕ) : ℕ × ℕ :=
  let m := n - 1
  let g := (lengthFactor m).gcd (border m)
  (g, ((lengthFactor m / g) * delta m).natAbs)

/-- The integral cokernel for every positive path order, in invariant-factor order. -/
theorem invariant_factors {n : ℕ} (hn : 0 < n) :
    Nonempty (CriticalGroup n ≃+ ZMod (invariantFactors n).1 × ZMod (invariantFactors n).2) ∧
    (invariantFactors n).1 ∣ (invariantFactors n).2 ∧
    (invariantFactors n).1 * (invariantFactors n).2 = (n+2) * (TamimiArithmetic.U n).natAbs := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let L := lengthFactor m
  let B := border m
  let D := delta m
  let g := L.gcd B
  let l : ℤ := L / g
  let b : ℤ := B / g
  have hLpos : 0 < L := by dsimp [L, lengthFactor]; omega
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_left _ hLpos.ne'
  have hl : L = (g : ℤ) * l := (Int.mul_ediv_cancel' (Int.gcd_dvd_left L B)).symm
  have hb : B = (g : ℤ) * b := (Int.mul_ediv_cancel' (Int.gcd_dvd_right L B)).symm
  have hd : D = (g : ℤ) * (2*b-l) := by
    have h := twice_border m
    change 2*B = L+D at h
    linear_combination 2*hb - hl - h
  have hc : IsCoprime l b :=
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_ediv_gcd_ediv_gcd hg)
  obtain ⟨u,v,huv⟩ := hc
  have hDpos : 0 < D := by have := growth m; dsimp [D, delta]; omega
  have hq : (((l*D).natAbs : ℕ) : ℤ) = l*D :=
    Int.natAbs_of_nonneg (mul_nonneg (Int.ediv_nonneg hLpos.le (Int.natCast_nonneg _)) hDpos.le)
  change Nonempty (SandpileAt m ≃+ ZMod g × ZMod (l*D).natAbs) ∧
    g ∣ (l*D).natAbs ∧ g * (l*D).natAbs = (m+1+2) * (TamimiArithmetic.U (m+1)).natAbs
  refine ⟨⟨generalEquiv m g (l*D).natAbs l b (2*b-l) u v hl hb hd huv hq⟩, ?_, ?_⟩
  · apply Int.natCast_dvd_natCast.mp
    rw [hq]
    exact dvd_mul_of_dvd_right ⟨_, hd⟩ _
  · apply Int.natCast_inj.mp
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [hq]
    have hU : TamimiArithmetic.U (m+1) = D := (delta_eq_U m).symm
    rw [hU, Int.natAbs_of_nonneg hDpos.le, ← mul_assoc, ← hl]
    dsimp [L, lengthFactor]
    ring

#print axioms twice_border
#print axioms invariant_factors

end TamimiSandpile
