module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-! # Regular partitions at the two indices adjacent to the proposed threshold

The counts are cardinalities of mathlib's finite sets of restricted partitions.
A certified recurrence splits each set according to the presence of its largest allowed part.
-/

namespace HeimNeuhauserThreshold

/-- The number of partitions with no part divisible by `k`. -/
noncomputable def p_k (k n : ℕ) : ℕ :=
  (Nat.Partition.restricted n (fun j => ¬ k ∣ j)).card

/-- The unrestricted partition number. -/
noncomputable def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- No part of a partition of `n` can reach a larger modulus. -/
theorem p_k_eq_p_of_lt {n k : ℕ} (h : n < k) : p_k k n = p n := by
  unfold p_k p Nat.Partition.restricted
  rw [Finset.filter_true_of_mem]
  · exact Finset.card_univ
  · intro x _ j hj hd
    have := Nat.le_of_dvd (x.parts_pos hj) hd
    have := Nat.Partition.le_of_mem_parts hj
    omega

private abbrev Bounded (k r n : ℕ) :=
  {x : Nat.Partition n // ∀ j ∈ x.parts, j ≤ r ∧ ¬ k ∣ j}

private noncomputable def boundCount (k r n : ℕ) := Fintype.card (Bounded k r n)

private theorem boundCount_self (k n : ℕ) : boundCount k n n = p_k k n := by
  unfold boundCount Bounded p_k Nat.Partition.restricted
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h j hj => (h j hj).2,
    fun h j hj => ⟨Nat.Partition.le_of_mem_parts hj, h j hj⟩⟩

/-- With no copy of the largest candidate part, the bound decreases by one. -/
private def noTop (k r n : ℕ) :
    {x : Bounded k (r+1) n // r+1 ∉ x.val.parts} ≃ Bounded k r n where
  toFun x := ⟨x.val.val, fun j hj => by
    have h := x.val.property j hj
    have hne : j ≠ r+1 := fun e => x.property (e ▸ hj)
    exact ⟨by omega, h.2⟩⟩
  invFun x := ⟨⟨x.val, fun j hj => ⟨Nat.le_succ_of_le (x.property j hj).1, (x.property j hj).2⟩⟩,
    fun hj => Nat.not_succ_le_self r (x.property _ hj).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Removing one copy of the largest part lowers the total by that part. -/
private def withTop (k r n : ℕ) (hk : ¬ k ∣ r+1) (hn : r+1 ≤ n) :
    {x : Bounded k (r+1) n // r+1 ∈ x.val.parts} ≃ Bounded k (r+1) (n-(r+1)) where
  toFun x := ⟨⟨x.val.val.parts.erase (r+1),
    fun hj => x.val.val.parts_pos (Multiset.mem_of_mem_erase hj), by
      have he := congrArg Multiset.sum (Multiset.cons_erase x.property)
      rw [Multiset.sum_cons, x.val.val.parts_sum] at he
      omega⟩, fun j hj => x.val.property j (Multiset.mem_of_mem_erase hj)⟩
  invFun x :=
    ⟨⟨⟨(r+1) ::ₘ x.val.parts, by
        intro j hj
        rcases Multiset.mem_cons.mp hj with rfl | h
        · omega
        · exact x.val.parts_pos h
      , by rw [Multiset.sum_cons, x.val.parts_sum]; omega⟩, by
        intro j hj
        rcases Multiset.mem_cons.mp hj with rfl | h
        · exact ⟨le_rfl, hk⟩
        · exact x.property _ h⟩, Multiset.mem_cons_self _ _⟩
  left_inv x := Subtype.ext (Subtype.ext (Nat.Partition.ext (Multiset.cons_erase x.property)))
  right_inv x := Subtype.ext (Nat.Partition.ext (Multiset.erase_cons_head _ _))

private theorem boundCount_step (k r n : ℕ) :
    boundCount k (r+1) n = boundCount k r n +
      if ¬ k ∣ r+1 ∧ r+1 ≤ n then boundCount k (r+1) (n-(r+1)) else 0 := by
  let hasTop := fun x : Bounded k (r+1) n => r+1 ∈ x.val.parts
  have split := Fintype.card_congr (Equiv.sumCompl hasTop)
  rw [Fintype.card_sum] at split
  have no := Fintype.card_congr (noTop k r n)
  change Fintype.card {x // ¬hasTop x} = boundCount k r n at no
  change _ = boundCount k (r+1) n at split
  rw [no] at split
  by_cases h : ¬ k ∣ r+1 ∧ r+1 ≤ n
  · simp only [h]
    rw [← split, Nat.add_comm]
    exact congrArg (boundCount k r n + ·) (Fintype.card_congr (withTop k r n h.1 h.2))
  · simp only [h, ↓reduceIte, Nat.add_zero]
    rw [← split]
    have empty : IsEmpty {x // hasTop x} := ⟨fun x =>
      h ⟨(x.val.property _ x.property).2, Nat.Partition.le_of_mem_parts x.property⟩⟩
    simp

private theorem boundCount_zero (k n : ℕ) : boundCount k 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    let x : Bounded k 0 0 := ⟨default, by simp⟩
    let _ : Unique (Bounded k 0 0) := ⟨⟨x⟩, fun y => Subsingleton.elim y x⟩
    simp [boundCount]
  | succ n =>
    have empty : IsEmpty (Bounded k 0 (n+1)) := ⟨fun x => by
      have e : x.val.parts = 0 := Multiset.eq_zero_of_forall_notMem fun j hj => by
        have := (x.property j hj).1
        have := x.val.parts_pos hj
        omega
      have := x.val.parts_sum
      simp [e] at this⟩
    simp [boundCount]

/-- A finite certificate for the unrestricted bounded counts. Row `r` is
indexed by total degree, and permits parts from 1 through `r`. -/
private def ordinaryRows : List (List ℕ) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16],
    [1, 1, 2, 3, 4, 5, 7, 8, 10, 12, 14, 16, 19, 21, 24, 27, 30, 33, 37, 40, 44, 48, 52, 56, 61, 65, 70, 75, 80, 85, 91],
    [1, 1, 2, 3, 5, 6, 9, 11, 15, 18, 23, 27, 34, 39, 47, 54, 64, 72, 84, 94, 108, 120, 136, 150, 169, 185, 206, 225, 249, 270, 297],
    [1, 1, 2, 3, 5, 7, 10, 13, 18, 23, 30, 37, 47, 57, 70, 84, 101, 119, 141, 164, 192, 221, 255, 291, 333, 377, 427, 480, 540, 603, 674],
    [1, 1, 2, 3, 5, 7, 11, 14, 20, 26, 35, 44, 58, 71, 90, 110, 136, 163, 199, 235, 282, 331, 391, 454, 532, 612, 709, 811, 931, 1057, 1206],
    [1, 1, 2, 3, 5, 7, 11, 15, 21, 28, 38, 49, 65, 82, 105, 131, 164, 201, 248, 300, 364, 436, 522, 618, 733, 860, 1009, 1175, 1367, 1579, 1824],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 29, 40, 52, 70, 89, 116, 146, 186, 230, 288, 352, 434, 525, 638, 764, 919, 1090, 1297, 1527, 1801, 2104, 2462],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 41, 54, 73, 94, 123, 157, 201, 252, 318, 393, 488, 598, 732, 887, 1076, 1291, 1549, 1845, 2194, 2592, 3060],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 128, 164, 212, 267, 340, 423, 530, 653, 807, 984, 1204, 1455, 1761, 2112, 2534, 3015, 3590],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 76, 99, 131, 169, 219, 278, 355, 445, 560, 695, 863, 1060, 1303, 1586, 1930, 2331, 2812, 3370, 4035],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 100, 133, 172, 224, 285, 366, 460, 582, 725, 905, 1116, 1380, 1686, 2063, 2503, 3036, 3655, 4401],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 134, 174, 227, 290, 373, 471, 597, 747, 935, 1158, 1436, 1763, 2164, 2637, 3210, 3882, 4691],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 175, 229, 293, 378, 478, 608, 762, 957, 1188, 1478, 1819, 2241, 2738, 3345, 4057, 4920],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 230, 295, 381, 483, 615, 773, 972, 1210, 1508, 1861, 2297, 2815, 3446, 4192, 5096],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 296, 383, 486, 620, 780, 983, 1225, 1530, 1891, 2339, 2871, 3523, 4293, 5231],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 384, 488, 623, 785, 990, 1236, 1545, 1913, 2369, 2913, 3579, 4370, 5332],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 489, 625, 788, 995, 1243, 1556, 1928, 2391, 2943, 3621, 4426, 5409],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 626, 790, 998, 1248, 1563, 1939, 2406, 2965, 3651, 4468, 5465],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 791, 1000, 1251, 1568, 1946, 2417, 2980, 3673, 4498, 5507],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1001, 1253, 1571, 1951, 2424, 2991, 3688, 4520, 5537],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1254, 1573, 1954, 2429, 2998, 3699, 4535, 5559],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1574, 1956, 2432, 3003, 3706, 4546, 5574],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1957, 2434, 3006, 3711, 4553, 5585],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2435, 3008, 3714, 4558, 5592],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3009, 3716, 4561, 5597],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3717, 4563, 5600],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4564, 5602],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5603],
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604]]

private def entry (r n : ℕ) : ℕ := ((ordinaryRows.getD r []).getD n 0)

/-- All tested degrees are below twice the modulus. The table predicts the
unrestricted count less the contribution of one forbidden part, when present.
The verification below checks every predicted cell against the recurrence. -/
private def table (k r n : ℕ) : ℕ :=
  entry r n - if k ≤ r ∧ k ≤ n then entry r (n-k) else 0

private abbrev ValidTable (k : ℕ) :=
  (∀ n : Fin 31, table k 0 n = if n.val = 0 then 1 else 0) ∧
  (∀ (r : Fin 30) (n : Fin 31), table k (r.val+1) n = table k r n +
    if ¬ k ∣ r.val+1 ∧ r.val+1 ≤ n.val then table k (r.val+1) (n.val-(r.val+1)) else 0)

set_option maxHeartbeats 2000000 in
private theorem valid26 : ValidTable 26 := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem valid27 : ValidTable 27 := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem valid28 : ValidTable 28 := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem valid29 : ValidTable 29 := by decide +kernel

private theorem table_correct (k : ℕ) (hv : ValidTable k)
    (fuel r n : ℕ) (hf : r+n < fuel) (hr : r ≤ 30) (hn : n ≤ 30) :
    table k r n = boundCount k r n := by
  induction fuel generalizing r n with
  | zero => omega
  | succ fuel ih =>
    cases r with
    | zero => exact (hv.1 ⟨n, by omega⟩).trans (boundCount_zero k n).symm
    | succ r =>
      have step := hv.2 ⟨r, by omega⟩ ⟨n, by omega⟩
      change table k (r+1) n = table k r n +
        (if ¬ k ∣ r+1 ∧ r+1 ≤ n then table k (r+1) (n-(r+1)) else 0) at step
      rw [step, boundCount_step, ih r n (by omega) (by omega) hn]
      split_ifs with h
      · rw [ih (r+1) (n-(r+1)) (by omega) hr (by omega)]
      · rfl

private theorem compute_count (k n : ℕ) (hv : ValidTable k) (hn : n ≤ 30) :
    p_k k n = table k n n :=
  (boundCount_self k n).symm.trans (table_correct k hv (2*n+1) n n (by omega) hn hn).symm

/-- Signed log-concavity determinant. The subtraction takes place in the integers. -/
noncomputable def delta (k n : ℕ) : ℤ :=
  (p_k k n : ℤ)^2 - (p_k k (n-1) : ℤ) * (p_k k (n+1) : ℤ)

/-- The entire determinant stabilizes once both neighbors are below the modulus. -/
theorem delta_eq_ordinary_of_lt {n k : ℕ} (h : n+1 < k) :
    delta k n = (p n : ℤ)^2 - (p (n-1) : ℤ) * (p (n+1) : ℤ) := by
  unfold delta
  rw [p_k_eq_p_of_lt (k := k) (n := n) (by omega),
    p_k_eq_p_of_lt (k := k) (n := n-1) (by omega),
    p_k_eq_p_of_lt h]

/-- The unrestricted counts in all four degrees used by the two determinants. -/
theorem ordinary_values :
    p 24 = 1575 ∧ p 25 = 1958 ∧ p 26 = 2436 ∧ p 27 = 3010 := by
  have ordinary (n : ℕ) (hn : n < 28) : p n = table 28 n n :=
    (p_k_eq_p_of_lt hn).symm.trans (compute_count 28 n valid28 (by omega))
  rw [ordinary 24 (by decide), ordinary 25 (by decide), ordinary 26 (by decide),
    ordinary 27 (by decide)]
  decide +kernel

/-- A part of size 26 first changes the coefficient of degree 26. -/
theorem modulus_26_values : p_k 26 26 = 2435 ∧ p_k 26 27 = 3009 := by
  constructor
  · rw [compute_count 26 26 valid26 (by decide)]; decide +kernel
  · rw [compute_count 26 27 valid26 (by decide)]; decide +kernel

theorem modulus_27_value : p_k 27 27 = 3009 := by
  rw [compute_count 27 27 valid27 (by decide)]
  decide +kernel

/-- Uniform exact value at center 25. -/
theorem delta_25 {k : ℕ} (hk : 27 ≤ k) : delta k 25 = -2936 := by
  obtain ⟨h24, h25, h26, _⟩ := ordinary_values
  change (p_k k 25 : ℤ)^2 - (p_k k 24 : ℤ) * (p_k k 26 : ℤ) = _
  rw [p_k_eq_p_of_lt (k := k) (n := 25) (by omega),
    p_k_eq_p_of_lt (k := k) (n := 24) (by omega),
    p_k_eq_p_of_lt (k := k) (n := 26) (by omega),
    h25, h24, h26]
  decide

/-- Uniform exact value at center 26. -/
theorem delta_26 {k : ℕ} (hk : 28 ≤ k) : delta k 26 = 40516 := by
  obtain ⟨_, h25, h26, h27⟩ := ordinary_values
  change (p_k k 26 : ℤ)^2 - (p_k k 25 : ℤ) * (p_k k 27 : ℤ) = _
  rw [p_k_eq_p_of_lt (k := k) (n := 26) (by omega),
    p_k_eq_p_of_lt (k := k) (n := 25) (by omega),
    p_k_eq_p_of_lt (k := k) (n := 27) (by omega),
    h26, h25, h27]
  decide

/-- At the immediately smaller moduli, the neighboring coefficients change. -/
theorem exceptional_values :
    delta 26 25 = -1361 ∧ delta 26 26 = 37603 ∧ delta 27 26 = 42474 := by
  obtain ⟨h24, h25, h26, _⟩ := ordinary_values
  obtain ⟨a, b⟩ := modulus_26_values
  have c := modulus_27_value
  have s24 : p_k 26 24 = p 24 := p_k_eq_p_of_lt (by decide)
  have s25 : p_k 26 25 = p 25 := p_k_eq_p_of_lt (by decide)
  have t25 : p_k 27 25 = p 25 := p_k_eq_p_of_lt (by decide)
  have t26 : p_k 27 26 = p 26 := p_k_eq_p_of_lt (by decide)
  change ((p_k 26 25 : ℤ)^2 - (p_k 26 24 : ℤ) * (p_k 26 26 : ℤ) = _) ∧
    ((p_k 26 26 : ℤ)^2 - (p_k 26 25 : ℤ) * (p_k 26 27 : ℤ) = _) ∧
    ((p_k 27 26 : ℤ)^2 - (p_k 27 25 : ℤ) * (p_k 27 27 : ℤ) = _)
  rw [s24, s25, t25, t26, a, b, c, h24, h25, h26]
  decide

/-- Modulus 26 refutes extending the stable value at center 25 down one modulus. -/
theorem delta_25_counterexample : ¬ (∀ k : ℕ, 26 ≤ k → delta k 25 = -2936) := by
  intro h
  have := h 26 (by decide)
  have := exceptional_values.1
  omega

theorem signs_at_25_and_26 {k : ℕ} (hk : 26 ≤ k) : delta k 25 < 0 ∧ 0 < delta k 26 := by
  obtain ⟨a, b, c⟩ := exceptional_values
  by_cases h : k = 26
  · subst k
    omega
  have d := delta_25 (k := k) (by omega)
  by_cases h' : k = 27
  · subst k
    omega
  have e := delta_26 (k := k) (by omega)
  omega

/-- The modulus cutoff in the proposed uniform threshold cannot be lowered:
modulus 29 has a later failure, at center 29. -/
theorem delta_29_at_29 : delta 29 29 = -1858 := by
  have a : p_k 29 28 = 3718 := by rw [compute_count 29 28 valid29 (by decide)]; decide +kernel
  have b : p_k 29 29 = 4564 := by rw [compute_count 29 29 valid29 (by decide)]; decide +kernel
  have c : p_k 29 30 = 5603 := by rw [compute_count 29 30 valid29 (by decide)]; decide +kernel
  change (p_k 29 29 : ℤ)^2 - (p_k 29 28 : ℤ) * (p_k 29 30 : ℤ) = _
  rw [a, b, c]
  decide

/-- A threshold valid at all subsequent centers must be at least 26. -/
theorem threshold_lower_bound {k N : ℕ} (hk : 26 ≤ k)
    (h : ∀ n, N ≤ n → 0 ≤ delta k n) : 26 ≤ N := by
  by_contra! hN
  have := h 25 (by omega)
  have := (signs_at_25_and_26 hk).1
  omega

#print axioms p_k_eq_p_of_lt
#print axioms delta_eq_ordinary_of_lt
#print axioms ordinary_values
#print axioms modulus_26_values
#print axioms modulus_27_value
#print axioms delta_25
#print axioms delta_26
#print axioms exceptional_values
#print axioms delta_25_counterexample
#print axioms signs_at_25_and_26
#print axioms delta_29_at_29
#print axioms threshold_lower_bound

end HeimNeuhauserThreshold
