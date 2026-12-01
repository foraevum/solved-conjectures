import Mathlib.Data.List.Sort
import Mathlib.Data.List.Dedup
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum

/-! Practical numbers are defined by sums of distinct positive divisors. -/

namespace PracticalPowers

/-- Each positive integer through `n` is the sum of a subset of the positive divisors. -/
def IsPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ k, 1 ≤ k → k ≤ n → ∃ s : Finset ℕ, s ⊆ n.divisors ∧ ∑ d ∈ s, d = k

private theorem divisor_gap {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (allowed : Finset ℕ) (hsmall : ∀ d ∈ n.divisors, d ≤ k → d ∈ allowed)
    (htotal : ∑ d ∈ allowed, d < k) : ¬ IsPractical n := by
  rintro ⟨_, h⟩
  obtain ⟨s, hs, hsum⟩ := h k hk hkn
  have hsub : s ⊆ allowed := by
    intro d hd
    apply hsmall d (hs hd)
    rw [← hsum]
    exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
  have hle : ∑ d ∈ s, d ≤ ∑ d ∈ allowed, d := Finset.sum_le_sum_of_subset hsub
  omega

private theorem even_residues :
    ∀ d : Fin 14, ∀ r : Fin d.val, d.val ∣ (2 * r.val)^30 + 2 →
      d.val ∈ ({1, 2, 3, 6} : Finset ℕ) := by decide

/-- For even inputs, the divisors through 13 lie in a set whose sum is 12. -/
theorem even_small_divisors {x d : ℕ} (he : 2 ∣ x) (hd : d ∣ x^30 + 2)
    (hpos : 0 < d) (hle : d ≤ 13) : d ∈ ({1, 2, 3, 6} : Finset ℕ) := by
  obtain ⟨a, rfl⟩ := he
  have hc := (((Nat.mod_modEq a d).mul_left 2).pow 30).add_right 2
  exact even_residues ⟨d, by omega⟩ ⟨a % d, Nat.mod_lt _ hpos⟩
    ((hc.dvd_iff (dvd_refl d)).2 hd)

/-- No positive natural input has a practical thirtieth power shifted by two. -/
theorem thirtieth_power_add_two {x : ℕ} (hx : 0 < x) : ¬ IsPractical (x^30 + 2) := by
  by_cases he : 2 ∣ x
  · have h₂ : 2 ≤ x := Nat.le_of_dvd hx he
    have h13 : 13 ≤ x^30 + 2 := by
      have hp := Nat.pow_le_pow_left h₂ 30
      norm_num at hp
      omega
    apply divisor_gap (k := 13) (by decide) h13 {1, 2, 3, 6}
    · exact fun d hd hle => even_small_divisors he (Nat.dvd_of_mem_divisors hd)
        (Nat.pos_of_mem_divisors hd) hle
    · decide
  · have hodd : x ≡ 1 [MOD 2] := by
      change x % 2 = 1
      omega
    have hshift : x^30 + 2 ≡ 1 [MOD 2] := ((hodd.pow 30).add_right 2).trans (by decide)
    apply divisor_gap (k := 2) (by decide) (by omega) {1}
    · intro d hd hle
      have hp := Nat.pos_of_mem_divisors hd
      have hnd : ¬ 2 ∣ x^30 + 2 := fun h => by
        have := (hshift.dvd_iff (dvd_refl 2)).1 h
        omega
      have hdiv := Nat.dvd_of_mem_divisors hd
      have : d = 1 := by
        by_contra h
        obtain rfl : d = 2 := by omega
        exact hnd hdiv
      simp [this]
    · decide

/-- Every positive multiple of 30 gives a counterexample exponent for every positive base. -/
theorem multiple_of_thirty {q : ℕ} (hq : 0 < q) (m : ℕ) :
    ¬ IsPractical (q^(30*m) + 2) := by
  rw [Nat.mul_comm 30 m, pow_mul]
  exact thirtieth_power_add_two (pow_pos hq _)


/-- Divisors reach every positive target below twice the number within a factor of two. -/
def DenseDivisors (n : ℕ) : Prop :=
  ∀ k, 0 < k → k < 2*n → ∃ d, d ∣ n ∧ d ≤ k ∧ k < 2*d

private theorem dense_one : DenseDivisors 1 := by
  intro k hk h
  exact ⟨1, dvd_refl _, by omega, by omega⟩

/-- The divisor families of `n` and their `t`-multiples cover the enlarged interval. -/
theorem dense_mul {n t : ℕ} (hn : DenseDivisors n) (ht : 0 < t) (hle : t ≤ 2*n) :
    DenseDivisors (n*t) := by
  intro k hk hkmax
  by_cases h : k < 2*n
  · obtain ⟨d, hd, hdk, hkd⟩ := hn k hk h
    exact ⟨d, dvd_mul_of_dvd_left hd t, hdk, hkd⟩
  · have ht₁ : t ≤ k := by omega
    obtain ⟨d, hd, hdk, hkd⟩ := hn (k/t) (Nat.div_pos ht₁ ht)
      ((Nat.div_lt_iff_lt_mul ht).2 (by simpa [Nat.mul_assoc] using hkmax))
    refine ⟨d*t, mul_dvd_mul_right hd t, (Nat.le_div_iff_mul_le ht).1 hdk, ?_⟩
    simpa [Nat.mul_assoc] using (Nat.div_lt_iff_lt_mul ht).1 hkd

/-- Greedy subtraction works because the remainder is smaller than the selected divisor. -/
theorem practical_of_dense {n : ℕ} (hn : 0 < n) (hdense : DenseDivisors n) : IsPractical n := by
  refine ⟨hn, fun k hk₁ hkn => ?_⟩
  clear hk₁
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · subst k
      exact ⟨∅, Finset.empty_subset _, by simp⟩
    obtain ⟨d, hd, hdk, hkd⟩ := hdense k (by omega) (by omega)
    have hr : k-d < d := by omega
    obtain ⟨s, hs, hsum⟩ := ih (k-d) (by omega) (by omega)
    have hnot : d ∉ s := by
      intro hmem
      have hle : d ≤ ∑ x ∈ s, x := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
      omega
    refine ⟨insert d s, Finset.insert_subset (Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩) hs, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

/-- Powers of two have dense divisors and hence are practical. -/
theorem power_two_dense (j : ℕ) : DenseDivisors (2^j) := by
  induction j with
  | zero => simpa using dense_one
  | succ j ih =>
    rw [pow_succ]
    exact dense_mul ih (by decide) (by have := Nat.two_pow_pos j; omega)

theorem power_two_practical (j : ℕ) : IsPractical (2^j) :=
  practical_of_dense (Nat.two_pow_pos j) (power_two_dense j)

private theorem seed_two : DenseDivisors 2 := by simpa using power_two_dense 1

theorem seed_nine_dense : DenseDivisors (2*(2^9+1)) := by
  have a := dense_mul (t := 3) seed_two (by decide) (by decide)
  have b := dense_mul (t := 3) a (by decide) (by decide)
  have c := dense_mul (t := 3) b (by decide) (by decide)
  exact dense_mul (t := 19) c (by decide) (by decide)

theorem seed_thirty_five_dense : DenseDivisors (2*(2^35+1)) := by
  have a := dense_mul (t := 3) seed_two (by decide) (by decide)
  have b := dense_mul (t := 11) a (by decide) (by decide)
  have c := dense_mul (t := 43) b (by decide) (by decide)
  have d := dense_mul (t := 281) c (by decide) (by decide)
  have e := dense_mul (t := 86171) d (by decide) (by decide)
  convert e using 1

/-- A common practical base for the two first exponents, 3 and 5. -/
theorem four_cubic_and_quintic : IsPractical 4 ∧ IsPractical (4^3) ∧ IsPractical (4^3+2) ∧
    IsPractical (4^5) ∧ IsPractical (4^5+2) := by
  have a := dense_mul (t := 3) seed_two (by decide) (by decide)
  exact ⟨power_two_practical 2, power_two_practical 6,
    practical_of_dense (by decide) (dense_mul (t := 11) a (by decide) (by decide)),
    power_two_practical 10, practical_of_dense (by decide) seed_nine_dense⟩


/- The positive construction uses absolute cyclotomic values at a negative input.
   For an odd index the product over its divisors is exactly x^n + 1. -/

private noncomputable def atom (x d : ℕ) : ℕ :=
  ((Polynomial.cyclotomic d ℤ).eval (-(x : ℤ))).natAbs

private theorem neg_sub_one_natAbs (n : ℕ) : (-(n:ℤ) - 1).natAbs = n+1 := by
  have h : -(n:ℤ) - 1 = -((n+1 : ℕ) : ℤ) := by rw [Nat.cast_add_one]; ring
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]

private theorem atom_one (x : ℕ) : atom x 1 = x+1 := by
  simpa only [atom, Polynomial.cyclotomic_one, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one] using neg_sub_one_natAbs x

private theorem atom_expand {n p : ℕ} (hp : p.Prime) (ho : Odd p) (x : ℕ) :
    atom (x^p) n = if p ∣ n then atom x (n*p) else atom x (n*p) * atom x n := by
  have h := congrArg Int.natAbs (Polynomial.expand_eval p (Polynomial.cyclotomic n ℤ) (-(x:ℤ)))
  by_cases hd : p ∣ n
  · simpa [atom, hp, hd, ho.neg_pow] using h.symm
  · simpa [atom, hp, hd, ho.neg_pow, Int.natAbs_mul] using h.symm

private def degree : List ℕ → ℕ
  | [] => 1
  | p :: ps => (if p ∣ ps.prod then p else p - 1) * degree ps

private def err : List ℕ → ℕ
  | [] => 1
  | p :: ps => if p ∣ ps.prod then err ps else err ps + err ps

private abbrev primeRow (ps : List ℕ) : Prop := ∀ p ∈ ps, p.Prime ∧ Odd p

/-- The degree approximation differs from the atom by a factor of at most 2^E
in either direction. At a new prime the atom is the quotient of the old
polynomial at x^p by the old polynomial at x, so its error bound squares. -/
private def bounds (n D E : ℕ) : Prop :=
  ∀ x : ℕ, 2 ≤ x → x^D ≤ 2^E * atom x n ∧ atom x n ≤ 2^E * x^D

private theorem bounds_new_prime {n D E p : ℕ} (h : bounds n D E) (hp : p.Prime)
    (ho : Odd p) (hd : ¬ p ∣ n) : bounds (p*n) ((p-1)*D) (E+E) := by
  intro x hx
  have hp₀ : 1 ≤ p := hp.pos
  have hxₚ : 2 ≤ x^p := hx.trans (Nat.le_self_pow hp.ne_zero x)
  obtain ⟨l, u⟩ := h x hx
  obtain ⟨lp, up⟩ := h (x^p) hxₚ
  have he : atom (x^p) n = atom x (p*n) * atom x n := by
    simpa [hd, Nat.mul_comm p n] using atom_expand hp ho x (n := n)
  have hpow : (x^p)^D = x^((p-1)*D) * x^D := by
    calc
      _ = x^(p*D) := (pow_mul x p D).symm
      _ = x^(((p-1)+1)*D) := by rw [Nat.sub_add_cancel hp₀]
      _ = _ := by rw [Nat.add_mul, one_mul, pow_add]
  rw [he, hpow] at lp up
  rw [pow_add]
  have hpos : 0 < x^D := pow_pos (by omega) _
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := x^D) _ hpos
    calc
      _ ≤ 2^E * (atom x (p*n) * atom x n) := lp
      _ ≤ 2^E * (atom x (p*n) * (2^E * x^D)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_right (c := x^D) _ hpos
    calc
      _ ≤ atom x (p*n) * (2^E * atom x n) := Nat.mul_le_mul_left _ l
      _ = 2^E * (atom x (p*n) * atom x n) := by ring
      _ ≤ 2^E * (2^E * (x^((p-1)*D) * x^D)) := Nat.mul_le_mul_left _ up
      _ = _ := by ring

private theorem bounds_row (ps : List ℕ) (hs : primeRow ps) :
    bounds ps.prod (degree ps) (err ps) := by
  induction ps with
  | nil =>
    intro x hx
    simp only [List.prod_nil, degree, err, atom_one, pow_one]
    omega
  | cons p ps ih =>
    have ⟨hp, ho⟩ := hs p (by simp)
    have h := ih (fun q hq => hs q (by simp [hq]))
    by_cases hd : p ∣ ps.prod
    · intro x hx
      have he := atom_expand hp ho x (n := ps.prod)
      have hxₚ : 2 ≤ x^p := hx.trans (Nat.le_self_pow hp.ne_zero x)
      have heq : atom (x^p) ps.prod = atom x (ps.prod*p) := by simpa [hd] using he
      simp only [degree, err, ite_eq_left hd, List.prod_cons, pow_mul]
      rw [Nat.mul_comm p ps.prod, ← heq]
      exact h (x^p) hxₚ
    · simpa [degree, err, hd] using bounds_new_prime h hp ho hd

/-- L certifies that the current dense product is at least x^L. Each next
factor fits inside that product and increases the certified exponent by D-E. -/
private def checks (L : ℕ) : List (List ℕ) → Bool
  | [] => true
  | ps :: rest => decide (err ps ≤ degree ps ∧ degree ps + err ps ≤ L) &&
      checks (L + (degree ps - err ps)) rest

private theorem dense_chain (x : ℕ) (hx : 2 ≤ x) (rows : List (List ℕ)) (P L : ℕ)
    (hd : DenseDivisors P) (hL : x^L ≤ P) (hc : checks L rows = true)
    (hp : ∀ ps ∈ rows, primeRow ps) :
    DenseDivisors (P * (rows.map (fun ps => atom x ps.prod)).prod) := by
  induction rows generalizing P L with
  | nil => simpa using hd
  | cons ps rest ih =>
    obtain ⟨⟨hED, hDE⟩, hr⟩ : (err ps ≤ degree ps ∧ degree ps + err ps ≤ L) ∧
        checks (L + (degree ps - err ps)) rest = true := by simpa [checks] using hc
    obtain ⟨lo, hi⟩ := bounds_row ps (hp ps (by simp)) x hx
    have hE := Nat.pow_le_pow_left hx (err ps)
    have hxpos : 0 < x := by omega
    have hexp : x^(degree ps - err ps) ≤ atom x ps.prod := by
      apply Nat.le_of_mul_le_mul_right (c := x^(err ps)) _ (pow_pos hxpos _)
      rw [← pow_add, Nat.sub_add_cancel hED]
      exact lo.trans ((Nat.mul_le_mul_right (atom x ps.prod) hE).trans_eq (Nat.mul_comm _ _))
    have hpos := (pow_pos hxpos (degree ps - err ps)).trans_le hexp
    have hle : atom x ps.prod ≤ P := calc
      _ ≤ 2^(err ps) * x^(degree ps) := hi
      _ ≤ x^(err ps) * x^(degree ps) := Nat.mul_le_mul_right _ hE
      _ = x^(degree ps + err ps) := by rw [pow_add, Nat.mul_comm]
      _ ≤ x^L := Nat.pow_le_pow_right hxpos hDE
      _ ≤ P := hL
    have hlo : x^(L + (degree ps - err ps)) ≤ P * atom x ps.prod := by
      rw [pow_add]
      exact Nat.mul_le_mul hL hexp
    simpa [Nat.mul_assoc] using ih (P * atom x ps.prod) (L + (degree ps - err ps))
      (dense_mul hd hpos (by omega)) hlo hr (fun s hs => hp s (by simp [hs]))

/-- Products of sublists give all divisors of a product of primes. Keeping a list
makes the finite membership certificates reducible directly in the kernel. -/
private def parts : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => ((parts ps) ++ (parts ps).map (p * ·)).dedup

private theorem parts_nodup (ps : List ℕ) : (parts ps).Nodup := by
  cases ps with
  | nil => simp [parts]
  | cons p ps => exact List.nodup_dedup _

open scoped Pointwise in
private theorem parts_spec (ps : List ℕ) (hp : primeRow ps) :
    (parts ps).toFinset = ps.prod.divisors := by
  induction ps with
  | nil => simp [parts]
  | cons p ps ih =>
    have hp₁ := (hp p (by simp)).1
    have ht := ih (fun q hq => hp q (by simp [hq]))
    rw [List.prod_cons, Nat.divisors_mul, hp₁.divisors, ← ht]
    ext d
    simp only [parts, List.mem_toFinset, List.mem_dedup, List.mem_append, List.mem_map,
      Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨z, hz, rfl⟩)
      · exact ⟨1, Or.inl rfl, d, h, one_mul _⟩
      · exact ⟨p, Or.inr rfl, z, hz, rfl⟩
    · rintro ⟨y, (rfl | rfl), z, hz, rfl⟩
      · exact Or.inl (by simpa using hz)
      · exact Or.inr ⟨z, hz, rfl⟩

private theorem divisor_product (x : ℕ) {ps : List ℕ} (ho : Odd ps.prod) (hp : primeRow ps) :
    ((parts ps).map (atom x)).prod = x^ps.prod+1 := by
  have hn : 0 < ps.prod := by
    obtain ⟨k, hk⟩ := ho
    omega
  have he := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ
  have hv := congrArg (fun f : Polynomial ℤ => Int.natAbsHom
    (Polynomial.evalRingHom (-(x:ℤ)) f)) he
  simp only [map_prod, map_sub, map_pow, map_one, Polynomial.coe_evalRingHom,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, ho.neg_pow] at hv
  rw [← List.prod_toFinset (atom x) (parts_nodup ps), parts_spec ps hp]
  calc
    _ = ∏ i ∈ ps.prod.divisors, Int.natAbsHom
        ((Polynomial.cyclotomic i ℤ).eval (-(x:ℤ))) := by
      apply Finset.prod_congr rfl
      intro i _
      rfl
    _ = Int.natAbsHom (-(x:ℤ)^ps.prod - 1) := hv
    _ = x^ps.prod+1 := by
      change (-(x:ℤ)^ps.prod - 1).natAbs = x^ps.prod+1
      simpa only [Nat.cast_pow] using neg_sub_one_natAbs (x^ps.prod)

private def certSort (xs : List ℕ) : List ℕ := List.insertionSort (· ≤ ·) xs

private theorem certSort_perm (xs : List ℕ) : (certSort xs).Perm xs :=
  List.perm_insertionSort (· ≤ ·) xs

/-- The permutation certificate asserts that the listed prime factorizations give
exactly the additional indices required by the cyclotomic product identity. -/
private theorem assemble (a b : List ℕ) (rows : List (List ℕ)) (m n L x : ℕ)
    (hm : a.prod = m) (hn : b.prod = n) (ha : Odd a.prod) (hb : Odd b.prod)
    (hpa : primeRow a) (hpb : primeRow b) (hx : 2 ≤ x)
    (hc : checks L rows = true) (hp : ∀ ps ∈ rows, primeRow ps)
    (cert : certSort ((parts a) ++ rows.map List.prod) = certSort (parts b))
    (hd : DenseDivisors (2*(x^m+1))) (hL : x^L ≤ 2*(x^m+1)) :
    DenseDivisors (2*(x^n+1)) := by
  subst m
  subst n
  have hl := certSort_perm ((parts a) ++ rows.map List.prod)
  rw [cert] at hl
  have hperm := hl.symm.trans (certSort_perm (parts b))
  have he := (hperm.map (atom x)).prod_eq
  simp only [List.map_append, List.prod_append, divisor_product x ha hpa, divisor_product x hb hpb,
    List.map_map, Function.comp_def] at he
  rw [← he, ← Nat.mul_assoc]
  exact dense_chain x hx rows _ L hd hL hc hp

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/- Each table is obtained from the preceding subproducts by a single prime factor. -/
private theorem parts_3 : parts [3] =
    [1, 3] := by
  decide +kernel

private theorem parts_7 : parts [7] =
    [1, 7] := by
  decide +kernel

private theorem parts_13 : parts [13] =
    [1, 13] := by
  decide +kernel

private theorem parts_23 : parts [23] =
    [1, 23] := by
  decide +kernel

private theorem parts_3_3 : parts [3, 3] =
    [1, 3, 9] := by
  rw [parts, parts_3]
  decide +kernel

private theorem parts_5_7 : parts [5, 7] =
    [1, 7, 5, 35] := by
  rw [parts, parts_7]
  decide +kernel

private theorem parts_11_13 : parts [11, 13] =
    [1, 13, 11, 143] := by
  rw [parts, parts_13]
  decide +kernel

private theorem parts_19_23 : parts [19, 23] =
    [1, 23, 19, 437] := by
  rw [parts, parts_23]
  decide +kernel

private theorem parts_7_11_13 : parts [7, 11, 13] =
    [1, 13, 11, 143, 7, 91, 77, 1001] := by
  rw [parts, parts_11_13]
  decide +kernel

private theorem parts_17_19_23 : parts [17, 19, 23] =
    [1, 23, 19, 437, 17, 391, 323, 7429] := by
  rw [parts, parts_19_23]
  decide +kernel

private theorem parts_3_7_11_13 : parts [3, 7, 11, 13] =
    [1, 13, 11, 143, 7, 91, 77, 1001, 3, 39, 33, 429, 21, 273, 231, 3003] := by
  rw [parts, parts_7_11_13]
  decide +kernel

private theorem parts_13_17_19_23 : parts [13, 17, 19, 23] =
    [1, 23, 19, 437, 17, 391, 323, 7429, 13, 299, 247, 5681, 221, 5083, 4199, 96577] := by
  rw [parts, parts_17_19_23]
  decide +kernel

private theorem parts_3_3_7_11_13 : parts [3, 3, 7, 11, 13] =
    [1, 13, 11, 143, 7, 91, 77, 1001, 3, 39, 33, 429, 21, 273, 231, 3003, 9, 117, 99, 1287, 63, 
    819, 693, 9009] := by
  rw [parts, parts_3_7_11_13]
  decide +kernel

private theorem parts_11_13_17_19_23 : parts [11, 13, 17, 19, 23] =
    [1, 23, 19, 437, 17, 391, 323, 7429, 13, 299, 247, 5681, 221, 5083, 4199, 96577, 11, 253, 
    209, 4807, 187, 4301, 3553, 81719, 143, 3289, 2717, 62491, 2431, 55913, 46189, 1062347] := by
  rw [parts, parts_13_17_19_23]
  decide +kernel

private theorem parts_3_3_3_7_11_13 : parts [3, 3, 3, 7, 11, 13] =
    [1, 13, 11, 143, 7, 91, 77, 1001, 3, 39, 33, 429, 21, 273, 231, 3003, 9, 117, 99, 1287, 63, 
    819, 693, 9009, 27, 351, 297, 3861, 189, 2457, 2079, 27027] := by
  rw [parts, parts_3_3_7_11_13]
  decide +kernel

private theorem parts_7_11_13_17_19_23 : parts [7, 11, 13, 17, 19, 23] =
    [1, 23, 19, 437, 17, 391, 323, 7429, 13, 299, 247, 5681, 221, 5083, 4199, 96577, 11, 253, 
    209, 4807, 187, 4301, 3553, 81719, 143, 3289, 2717, 62491, 2431, 55913, 46189, 1062347, 
    7, 161, 133, 3059, 119, 2737, 2261, 52003, 91, 2093, 1729, 39767, 1547, 35581, 29393, 
    676039, 77, 1771, 1463, 33649, 1309, 30107, 24871, 572033, 1001, 23023, 19019, 437437, 
    17017, 391391, 323323, 7436429] := by
  rw [parts, parts_11_13_17_19_23]
  decide +kernel

private theorem parts_5_7_11_13_17_19_23 : parts [5, 7, 11, 13, 17, 19, 23] =
    [1, 23, 19, 437, 17, 391, 323, 7429, 13, 299, 247, 5681, 221, 5083, 4199, 96577, 11, 253, 
    209, 4807, 187, 4301, 3553, 81719, 143, 3289, 2717, 62491, 2431, 55913, 46189, 1062347, 
    7, 161, 133, 3059, 119, 2737, 2261, 52003, 91, 2093, 1729, 39767, 1547, 35581, 29393, 
    676039, 77, 1771, 1463, 33649, 1309, 30107, 24871, 572033, 1001, 23023, 19019, 437437, 
    17017, 391391, 323323, 7436429, 5, 115, 95, 2185, 85, 1955, 1615, 37145, 65, 1495, 
    1235, 28405, 1105, 25415, 20995, 482885, 55, 1265, 1045, 24035, 935, 21505, 17765, 
    408595, 715, 16445, 13585, 312455, 12155, 279565, 230945, 5311735, 35, 805, 665, 15295, 
    595, 13685, 11305, 260015, 455, 10465, 8645, 198835, 7735, 177905, 146965, 3380195, 
    385, 8855, 7315, 168245, 6545, 150535, 124355, 2860165, 5005, 115115, 95095, 2187185, 
    85085, 1956955, 1616615, 37182145] := by
  rw [parts, parts_7_11_13_17_19_23]
  decide +kernel

private theorem parts_5_5_7_11_13_17_19_23 : parts [5, 5, 7, 11, 13, 17, 19, 23] =
    [1, 23, 19, 437, 17, 391, 323, 7429, 13, 299, 247, 5681, 221, 5083, 4199, 96577, 11, 253, 
    209, 4807, 187, 4301, 3553, 81719, 143, 3289, 2717, 62491, 2431, 55913, 46189, 1062347, 
    7, 161, 133, 3059, 119, 2737, 2261, 52003, 91, 2093, 1729, 39767, 1547, 35581, 29393, 
    676039, 77, 1771, 1463, 33649, 1309, 30107, 24871, 572033, 1001, 23023, 19019, 437437, 
    17017, 391391, 323323, 7436429, 5, 115, 95, 2185, 85, 1955, 1615, 37145, 65, 1495, 
    1235, 28405, 1105, 25415, 20995, 482885, 55, 1265, 1045, 24035, 935, 21505, 17765, 
    408595, 715, 16445, 13585, 312455, 12155, 279565, 230945, 5311735, 35, 805, 665, 15295, 
    595, 13685, 11305, 260015, 455, 10465, 8645, 198835, 7735, 177905, 146965, 3380195, 
    385, 8855, 7315, 168245, 6545, 150535, 124355, 2860165, 5005, 115115, 95095, 2187185, 
    85085, 1956955, 1616615, 37182145, 25, 575, 475, 10925, 425, 9775, 8075, 185725, 325, 
    7475, 6175, 142025, 5525, 127075, 104975, 2414425, 275, 6325, 5225, 120175, 4675, 
    107525, 88825, 2042975, 3575, 82225, 67925, 1562275, 60775, 1397825, 1154725, 26558675, 
    175, 4025, 3325, 76475, 2975, 68425, 56525, 1300075, 2275, 52325, 43225, 994175, 38675, 
    889525, 734825, 16900975, 1925, 44275, 36575, 841225, 32725, 752675, 621775, 14300825, 
    25025, 575575, 475475, 10935925, 425425, 9784775, 8083075, 185910725] := by
  rw [parts, parts_5_7_11_13_17_19_23]
  decide +kernel

private def baseFiveRows : List (List ℕ) :=
  [[7], [11], [13], [3, 7], [3, 11], [3, 13], [3, 3, 7], [7, 11], [3, 3, 11], [7, 13],
   [3, 3, 13], [11, 13], [3, 7, 11], [3, 7, 13], [3, 11, 13], [3, 3, 7, 11], [3, 3, 7, 13],
   [7, 11, 13], [3, 3, 11, 13], [3, 7, 11, 13], [3, 3, 7, 11, 13]]

private theorem baseFive : DenseDivisors (2*(2^9009+1)) := by
  exact assemble [3, 3] [3, 3, 7, 11, 13] baseFiveRows 9 9009 10 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by
      rw [parts_3_3, parts_3_3_7_11_13]
      decide +kernel) seed_nine_dense (by decide)

private def stepFiveRows : List (List ℕ) :=
  [[3, 3, 3], [3, 3, 3, 7], [3, 3, 3, 11], [3, 3, 3, 13], [3, 3, 3, 7, 11], [3, 3, 3, 7, 13],
   [3, 3, 3, 11, 13], [3, 3, 3, 7, 11, 13]]

private theorem stepFive (x : ℕ) (hx : 2 ≤ x)
    (h : DenseDivisors (2*(x^9009+1))) : DenseDivisors (2*(x^27027+1)) := by
  apply assemble [3, 3, 7, 11, 13] [3, 3, 3, 7, 11, 13] stepFiveRows 9009 27027 9009 x
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx
    (by decide) (by decide) (by
      rw [parts_3_3_7_11_13, parts_3_3_3_7_11_13]
      decide +kernel) h
  exact (show ∀ y : ℕ, y ≤ 2*(y+1) by omega) _

/-- Every member of the tower for powers of five is practical. -/
theorem tower_five (j : ℕ) : IsPractical (2*(2^(9009*3^j)+1)) := by
  apply practical_of_dense (by positivity)
  induction j with
  | zero => simpa only [pow_zero, mul_one] using baseFive
  | succ j ih =>
    have hx : 2 ≤ (2 : ℕ)^(3^j) := Nat.le_self_pow (pow_ne_zero _ (by decide)) 2
    have hold : DenseDivisors (2*(((2 : ℕ)^(3^j))^9009+1)) := by
      simpa [← pow_mul, Nat.mul_comm 9009] using ih
    simpa only [← pow_mul, pow_succ 3, show ∀ t : ℕ, 9009*(t*3) = t*27027 by intro t; omega] using stepFive _ hx hold

#print axioms tower_five

private def baseThreeRows : List (List ℕ) :=
  [[11], [13], [17], [19], [23], [5, 11], [5, 13], [7, 11], [5, 17], [7, 13], [5, 19], [5, 23],
   [7, 17], [7, 19], [11, 13], [7, 23], [11, 17], [11, 19], [13, 17], [13, 19], [11, 23],
   [5, 7, 11], [13, 23], [17, 19], [5, 7, 13], [17, 23], [5, 7, 17], [19, 23], [5, 7, 19],
   [5, 11, 13], [5, 7, 23], [5, 11, 17], [7, 11, 13], [5, 11, 19], [5, 13, 17], [5, 13, 19],
   [5, 11, 23], [7, 11, 17], [5, 13, 23], [7, 11, 19], [7, 13, 17], [5, 17, 19], [7, 13, 19],
   [7, 11, 23], [5, 17, 23], [7, 13, 23], [5, 19, 23], [7, 17, 19], [11, 13, 17], [7, 17, 23],
   [11, 13, 19], [7, 19, 23], [11, 13, 23], [11, 17, 19], [5, 7, 11, 13], [13, 17, 19],
   [11, 17, 23], [5, 7, 11, 17], [11, 19, 23], [13, 17, 23], [5, 7, 11, 19], [5, 7, 13, 17],
   [13, 19, 23], [5, 7, 13, 19], [5, 7, 11, 23], [17, 19, 23], [5, 7, 13, 23], [5, 7, 17, 19],
   [5, 11, 13, 17], [5, 7, 17, 23], [5, 11, 13, 19], [5, 7, 19, 23], [5, 11, 13, 23],
   [7, 11, 13, 17], [5, 11, 17, 19], [7, 11, 13, 19], [5, 13, 17, 19], [5, 11, 17, 23],
   [7, 11, 13, 23], [5, 11, 19, 23], [5, 13, 17, 23], [7, 11, 17, 19], [5, 13, 19, 23],
   [7, 13, 17, 19], [7, 11, 17, 23], [7, 11, 19, 23], [7, 13, 17, 23], [5, 17, 19, 23],
   [7, 13, 19, 23], [11, 13, 17, 19], [7, 17, 19, 23], [11, 13, 17, 23], [5, 7, 11, 13, 17],
   [11, 13, 19, 23], [5, 7, 11, 13, 19], [11, 17, 19, 23], [5, 7, 11, 13, 23],
   [5, 7, 11, 17, 19], [13, 17, 19, 23], [5, 7, 13, 17, 19], [5, 7, 11, 17, 23],
   [5, 7, 11, 19, 23], [5, 7, 13, 17, 23], [5, 7, 13, 19, 23], [5, 11, 13, 17, 19],
   [5, 7, 17, 19, 23], [5, 11, 13, 17, 23], [5, 11, 13, 19, 23], [7, 11, 13, 17, 19],
   [7, 11, 13, 17, 23], [5, 11, 17, 19, 23], [7, 11, 13, 19, 23], [5, 13, 17, 19, 23],
   [7, 11, 17, 19, 23], [7, 13, 17, 19, 23], [11, 13, 17, 19, 23], [5, 7, 11, 13, 17, 19],
   [5, 7, 11, 13, 17, 23], [5, 7, 11, 13, 19, 23], [5, 7, 11, 17, 19, 23],
   [5, 7, 13, 17, 19, 23], [5, 11, 13, 17, 19, 23], [7, 11, 13, 17, 19, 23],
   [5, 7, 11, 13, 17, 19, 23]]

private theorem baseThree : DenseDivisors (2*(2^37182145+1)) := by
  exact assemble [5, 7] [5, 7, 11, 13, 17, 19, 23] baseThreeRows 35 37182145 36 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by
      rw [parts_5_7, parts_5_7_11_13_17_19_23]
      decide +kernel) seed_thirty_five_dense (by decide)

private def stepThreeRows : List (List ℕ) :=
  [[5, 5], [5, 5, 7], [5, 5, 11], [5, 5, 13], [5, 5, 17], [5, 5, 19], [5, 5, 23],
   [5, 5, 7, 11], [5, 5, 7, 13], [5, 5, 7, 17], [5, 5, 7, 19], [5, 5, 11, 13], [5, 5, 7, 23],
   [5, 5, 11, 17], [5, 5, 11, 19], [5, 5, 13, 17], [5, 5, 13, 19], [5, 5, 11, 23],
   [5, 5, 13, 23], [5, 5, 17, 19], [5, 5, 17, 23], [5, 5, 19, 23], [5, 5, 7, 11, 13],
   [5, 5, 7, 11, 17], [5, 5, 7, 11, 19], [5, 5, 7, 13, 17], [5, 5, 7, 13, 19],
   [5, 5, 7, 11, 23], [5, 5, 7, 13, 23], [5, 5, 7, 17, 19], [5, 5, 11, 13, 17],
   [5, 5, 7, 17, 23], [5, 5, 11, 13, 19], [5, 5, 7, 19, 23], [5, 5, 11, 13, 23],
   [5, 5, 11, 17, 19], [5, 5, 13, 17, 19], [5, 5, 11, 17, 23], [5, 5, 11, 19, 23],
   [5, 5, 13, 17, 23], [5, 5, 13, 19, 23], [5, 5, 17, 19, 23], [5, 5, 7, 11, 13, 17],
   [5, 5, 7, 11, 13, 19], [5, 5, 7, 11, 13, 23], [5, 5, 7, 11, 17, 19], [5, 5, 7, 13, 17, 19],
   [5, 5, 7, 11, 17, 23], [5, 5, 7, 11, 19, 23], [5, 5, 7, 13, 17, 23], [5, 5, 7, 13, 19, 23],
   [5, 5, 11, 13, 17, 19], [5, 5, 7, 17, 19, 23], [5, 5, 11, 13, 17, 23],
   [5, 5, 11, 13, 19, 23], [5, 5, 11, 17, 19, 23], [5, 5, 13, 17, 19, 23],
   [5, 5, 7, 11, 13, 17, 19], [5, 5, 7, 11, 13, 17, 23], [5, 5, 7, 11, 13, 19, 23],
   [5, 5, 7, 11, 17, 19, 23], [5, 5, 7, 13, 17, 19, 23], [5, 5, 11, 13, 17, 19, 23],
   [5, 5, 7, 11, 13, 17, 19, 23]]

private theorem stepThree (x : ℕ) (hx : 2 ≤ x)
    (h : DenseDivisors (2*(x^37182145+1))) : DenseDivisors (2*(x^185910725+1)) := by
  apply assemble [5, 7, 11, 13, 17, 19, 23] [5, 5, 7, 11, 13, 17, 19, 23] stepThreeRows 37182145 185910725 37182145 x
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx
    (by decide) (by decide) (by
      rw [parts_5_7_11_13_17_19_23, parts_5_5_7_11_13_17_19_23]
      decide +kernel) h
  exact (show ∀ y : ℕ, y ≤ 2*(y+1) by omega) _

/-- Every member of the tower for powers of three is practical. -/
theorem tower_three (j : ℕ) : IsPractical (2*(2^(37182145*5^j)+1)) := by
  apply practical_of_dense (by positivity)
  induction j with
  | zero => simpa only [pow_zero, mul_one] using baseThree
  | succ j ih =>
    have hx : 2 ≤ (2 : ℕ)^(5^j) := Nat.le_self_pow (pow_ne_zero _ (by decide)) 2
    have hold : DenseDivisors (2*(((2 : ℕ)^(5^j))^37182145+1)) := by
      simpa [← pow_mul, Nat.mul_comm 37182145] using ih
    simpa only [← pow_mul, pow_succ 5, show ∀ t : ℕ, 37182145*(t*5) = t*185910725 by intro t; omega] using stepThree _ hx hold

#print axioms tower_three

#print axioms even_small_divisors
#print axioms thirtieth_power_add_two
#print axioms multiple_of_thirty
#print axioms dense_mul
#print axioms practical_of_dense
#print axioms power_two_dense
#print axioms power_two_practical
#print axioms seed_nine_dense
#print axioms seed_thirty_five_dense
#print axioms four_cubic_and_quintic

end PracticalPowers


namespace PracticalPowers

/-- An order modulo a prime and the first nonzero digit of a principal unit
give a generator at every positive power of the prime. -/
private theorem tower_generator {p b u : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hb : b.Coprime p) (hu : ¬ (p : ℤ) ∣ (u : ℤ))
    (hfirst : orderOf (b : ZMod p) = p - 1)
    (hpower : b ^ (p - 1) = 1 + p * u) (n : ℕ) :
    Subgroup.zpowers (ZMod.unitOfCoprime b (hb.pow_right (n + 1))) = ⊤ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let g := ZMod.unitOfCoprime b (hb.pow_right (n + 1))
  have hcast : orderOf (b : ZMod (p^(n+1))) = orderOf g :=
    orderOf_injective (Units.coeHom _) Units.coeHom_injective g
  have small : p - 1 ∣ orderOf g := by
    have hd : p ∣ p^(n+1) := dvd_pow_self p (by omega)
    have hm := orderOf_map_dvd (ZMod.castHom hd (ZMod p)).toMonoidHom
      (b : ZMod (p^(n+1)))
    simpa only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_natCast,
      hfirst, hcast] using hm
  have principal : p^n ∣ orderOf g := by
    have he : (b : ZMod (p^(n+1)))^(p-1) = 1 + p * (u : ℤ) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (p^(n+1))) hpower
    rw [← hcast, ← ZMod.orderOf_one_add_mul_prime hp hodd (u : ℤ) hu n, ← he]
    exact orderOf_pow_dvd _
  have hc : Nat.Coprime (p^n) (p-1) := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_self_sub_right hp.pos]
    simp
  apply Subgroup.eq_top_of_card_eq _
  rw [Nat.card_zpowers]
  apply Nat.dvd_antisymm (orderOf_dvd_natCard g)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp]
  exact hc.mul_dvd_of_dvd_of_dvd principal small

/-- The target residue occurs at arbitrarily large indices of the tower. -/
private theorem unbounded_indices {p b A u : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hb : b.Coprime p) (hA : A.Coprime p) (hu : ¬ (p : ℤ) ∣ (u : ℤ))
    (hfirst : orderOf (b : ZMod p) = p - 1)
    (hpower : b ^ (p - 1) = 1 + p * u) (n B : ℕ) :
    ∃ j ≥ B, p^(n+1) ∣ A * b^j + 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let g := ZMod.unitOfCoprime b (hb.pow_right (n + 1))
  let a := ZMod.unitOfCoprime A (hA.pow_right (n + 1))
  have hall : Subgroup.zpowers g = ⊤ := tower_generator hp hodd hb hu hfirst hpower n
  have hz : -a⁻¹ ∈ Subgroup.zpowers g := hall ▸ Subgroup.mem_top _
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hz
  let j := k + orderOf g * B
  have hpos := orderOf_pos g
  have hlarge : B ≤ orderOf g * B := Nat.le_mul_of_pos_left _ hpos
  refine ⟨j, by dsimp [j]; omega, ?_⟩
  have hej : g^j = -a⁻¹ := by simpa [j, pow_add, pow_mul, pow_orderOf_eq_one] using hk
  have htarget : a * g ^ j = -1 := by rw [hej]; simp
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have h := congrArg (Units.val : (ZMod (p ^ (n+1)))ˣ → ZMod (p ^ (n+1))) htarget
  simpa [a, g, Units.val_pow_eq_pow_val, add_eq_zero_iff_eq_neg] using h

/-- Divisibility of the constructed exponents for the two rows. -/
theorem prime_power_indices (n B : ℕ) :
    (∃ j ≥ B, 3^(n+1) ∣ 37182145 * 5^j + 1) ∧
    (∃ j ≥ B, 5^(n+1) ∣ 9009 * 3^j + 1) := by
  constructor
  · apply unbounded_indices (u := 8) Nat.prime_three (by decide) (by decide) (by decide)
      (by decide) _ (by decide)
    exact orderOf_eq_prime (p := 2) (by decide) (by decide)
  · apply unbounded_indices (u := 16) (by decide) (by decide) (by decide) (by decide)
      (by decide) _ (by decide)
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

/-- Unbounded indices with the right residue produce infinitely many distinct bases. -/
theorem infinite_bases_of_tower {C A b : ℕ} (hC : 0 < C) (hA : 0 < A) (hb : 1 < b)
    (indices : ∀ B, ∃ j ≥ B, C ∣ A * b^j + 1)
    (tower : ∀ j : ℕ, IsPractical (2 * (2^(A*b^j) + 1))) :
    {q : ℕ | IsPractical q ∧ IsPractical (q^C) ∧ IsPractical (q^C+2)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨j, hj, d, hd⟩ := indices (C * (B+1))
  have h1 : j < b^j := Nat.lt_pow_self hb
  have h2 : b^j ≤ A * b^j := Nat.le_mul_of_pos_left _ hA
  have h3 : C * (B+1) ≤ C * d := by omega
  have hdB : B+1 ≤ d := Nat.le_of_mul_le_mul_left h3 hC
  have hpow : (2^d : ℕ)^C = 2^(A*b^j+1) := by rw [← pow_mul, hd, Nat.mul_comm d C]
  refine ⟨2^d, ⟨power_two_practical d, ?_, ?_⟩, lt_trans (by omega : B < d) d.lt_two_pow_self⟩
  · rw [hpow]
    exact power_two_practical _
  · rw [hpow, pow_succ]
    simpa [Nat.mul_add, Nat.mul_comm] using tower j

/-- The universal infinitude assertion fails already at exponent 30. -/
theorem conjecture_11_false :
    ¬ (∀ C : ℕ, 0 < C →
      {q : ℕ | IsPractical q ∧ IsPractical (q^C) ∧ IsPractical (q^C+2)}.Infinite) := by
  intro h
  obtain ⟨q, hq⟩ := (h 30 (by decide)).nonempty
  exact thirtieth_power_add_two hq.1.1 hq.2.2

/-- Both positive prime-power exponent families, for each fixed height. -/
theorem positive_prime_power_families {h : ℕ} (hh : 1 ≤ h) :
    (∀ p ∈ ({3, 5} : Finset ℕ),
      {q : ℕ | IsPractical q ∧ IsPractical (q^(p^h)) ∧ IsPractical (q^(p^h)+2)}.Infinite) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact infinite_bases_of_tower (A := 37182145) (b := 5) (by positivity) (by decide) (by decide)
      (fun B => (prime_power_indices n B).1) tower_three
  · exact infinite_bases_of_tower (A := 9009) (b := 3) (by positivity) (by decide) (by decide)
      (fun B => (prime_power_indices n B).2) tower_five

#print axioms conjecture_11_false
#print axioms positive_prime_power_families
#print axioms infinite_bases_of_tower
#print axioms prime_power_indices

end PracticalPowers
