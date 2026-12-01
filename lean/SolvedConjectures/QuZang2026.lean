import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! Hook counts over partitions into odd parts. Row and column indices start at zero. -/

namespace QuZang2026

/-- Weakly decreasing rows of positive odd length. Oddness implies positivity in ℕ. -/
def Good (xs : List ℕ) : Prop := xs.Pairwise (· ≥ ·) ∧ ∀ a ∈ xs, a % 2 = 1

/-- A partition of the prescribed size, with no repeated representation. -/
def OddPartition (n : ℕ) := {xs : List ℕ // Good xs ∧ xs.sum = n}

/-- Splitting the row list at a distinguished row also records its index. -/
@[ext] structure MarkedCell where
  above : List ℕ
  width : ℕ
  below : List ℕ
  col : ℕ
  deriving DecidableEq

def Valid (m : MarkedCell) : Prop :=
  Good m.above ∧ Good m.below ∧ m.width % 2 = 1 ∧
  (∀ a ∈ m.above, m.width ≤ a) ∧ (∀ a ∈ m.below, a ≤ m.width) ∧ m.col < m.width

def size (m : MarkedCell) := m.above.sum + m.width + m.below.sum

def overhang (xs : List ℕ) (j : ℕ) :=
  (xs.map (fun a => a - (if j < a then 1 else 0))).sum

/-- Boxes outside the hook: rows above, boxes left of the mark, and lower overhang. -/
def defect (m : MarkedCell) := m.above.sum + m.col + overhang m.below m.col

def Edge (n d : ℕ) (left : Bool) :=
  {m : MarkedCell // Valid m ∧ size m = n ∧ defect m = d ∧ decide (m.col = 0) = left}

/-! ## Diagrams and hook lengths -/

/-- The diagram consists of the columns strictly below the width of each row. -/
def Cell (xs : List ℕ) (i j : ℕ) : Prop := ∃ w, xs[i]? = some w ∧ j < w

def rows (m : MarkedCell) := m.above ++ m.width :: m.below

def columnHeight (xs : List ℕ) (j : ℕ) := (xs.filter (fun a => j < a)).length

/-- Column lengths of the transpose, as a list indexed from zero. -/
def conjugate (xs : List ℕ) := (List.range (xs.headD 0)).map (columnHeight xs)

/-- The marked box and the boxes to its right and below it. -/
def hookLength (m : MarkedCell) := m.width - m.col + columnHeight m.below m.col

theorem valid_iff (m : MarkedCell) : Valid m ↔ Good (rows m) ∧ m.col < m.width := by
  simp only [Valid, Good, rows, List.pairwise_append, List.pairwise_cons,
    List.forall_mem_cons, List.forall_mem_append]
  constructor
  · rintro ⟨⟨ha, oa⟩, ⟨hb, ob⟩, ow, hi, lo, hc⟩
    exact ⟨⟨⟨ha, ⟨lo, hb⟩, fun a h => ⟨hi a h, fun b hb' => (lo b hb').trans (hi a h)⟩⟩,
      oa, ow, ob⟩, hc⟩
  · rintro ⟨⟨⟨ha, ⟨lo,hb⟩, h⟩, oa, ow, ob⟩, hc⟩
    exact ⟨⟨ha, oa⟩, ⟨hb, ob⟩, ow, fun a ha' => (h a ha').1, lo, hc⟩

theorem rows_sum (m : MarkedCell) : (rows m).sum = size m := by
  simp [rows, size, Nat.add_assoc]

theorem marked_cell (m : MarkedCell) (h : Valid m) : Cell (rows m) m.above.length m.col := by
  refine ⟨m.width, ?_, (valid_iff m).mp h |>.2⟩
  simp [rows]

private theorem col_lt_head (m : MarkedCell) (h : Valid m) : m.col < (rows m).headD 0 := by
  rcases m with ⟨pre,w,post,j⟩
  rcases h with ⟨_, _, _, hi, _, hj⟩
  cases pre with
  | nil => simpa [rows] using hj
  | cons a as => exact lt_of_lt_of_le hj (hi a (by simp))

theorem conjugate_at_cell (m : MarkedCell) (h : Valid m) :
    (conjugate (rows m))[m.col]? = some (columnHeight (rows m) m.col) := by
  simp only [conjugate, List.getElem?_map, List.getElem?_range (col_lt_head m h), Option.map_some]

/-- In one-based notation this is λᵢ - j + (λ′ⱼ - i) + 1. -/
theorem hookLength_formula (m : MarkedCell) (h : Valid m) :
    hookLength m = (m.width - (m.col + 1)) +
      (columnHeight (rows m) m.col - (m.above.length + 1)) + 1 := by
  rcases h with ⟨_, _, _, hi, _, hj⟩
  have he : m.above.filter (fun a => decide (m.col < a)) = m.above :=
    List.filter_eq_self.mpr fun a ha => decide_eq_true (lt_of_lt_of_le hj (hi a ha))
  simp [rows, hookLength, columnHeight, List.filter_append, he, hj]
  omega

private theorem overhang_add_height (xs : List ℕ) (j : ℕ) :
    overhang xs j + columnHeight xs j = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : j < a
    · have ho : overhang (a :: xs) j = a - 1 + overhang xs j := by simp [overhang, h]
      have hc : columnHeight (a :: xs) j = columnHeight xs j + 1 := by simp [columnHeight, h]
      rw [ho, hc, List.sum_cons]
      omega
    · have ho : overhang (a :: xs) j = a + overhang xs j := by simp [overhang, h]
      have hc : columnHeight (a :: xs) j = columnHeight xs j := by simp [columnHeight, h]
      rw [ho, hc, List.sum_cons]
      omega

theorem hookLength_add_defect (m : MarkedCell) (h : Valid m) :
    hookLength m + defect m = size m := by
  have hj := ((valid_iff m).mp h).2
  have hb := overhang_add_height m.below m.col
  unfold hookLength defect size
  omega

theorem hookLength_positive (m : MarkedCell) (h : Valid m) : 0 < hookLength m := by
  have hj := ((valid_iff m).mp h).2
  unfold hookLength
  omega

/-- A coordinate cell determines its split representation uniquely. -/
def atCell (xs : List ℕ) (i j : ℕ) : MarkedCell :=
  ⟨xs.take i, xs[i]?.getD 0, xs.drop (i+1), j⟩

private theorem atCell_rows (m : MarkedCell) :
    atCell (rows m) m.above.length m.col = m := by
  cases m with
  | mk a w b j =>
    simp [atCell, rows]

private theorem recover_rows {xs : List ℕ} {i j : ℕ} (h : Cell xs i j) :
    rows (atCell xs i j) = xs := by
  obtain ⟨w, hw, _⟩ := h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  simp only [rows, atCell, hw, Option.getD_some]
  rw [List.getElem_cons_drop, List.take_append_drop]

private theorem recover_index {xs : List ℕ} {i j : ℕ} (h : Cell xs i j) :
    (atCell xs i j).above.length = i := by
  obtain ⟨w, hw, _⟩ := h
  exact List.length_take_of_le (List.getElem?_eq_some_iff.mp hw).choose.le

/-- Standard one-based formula evaluated at zero-based indices. -/
def hookAt (xs : List ℕ) (i j : ℕ) : ℕ :=
  (xs[i]?.getD 0 - (j+1)) + (columnHeight xs j - (i+1)) + 1

theorem hookAt_rows (m : MarkedCell) (h : Valid m) :
    hookAt (rows m) m.above.length m.col = hookLength m := by
  rw [hookLength_formula m h]
  have he : (rows m)[m.above.length]? = some m.width := by
    simp [rows]
  simp [hookAt, he]

/-- Choose a partition, then one of its diagram cells of the specified hook length. -/
def DiagramHook (k n : ℕ) :=
  {x : OddPartition n × ℕ × ℕ // Cell x.1.val x.2.1 x.2.2 ∧ hookAt x.1.val x.2.1 x.2.2 = k}

private def diagramEquiv (k n : ℕ) :
    {m : MarkedCell // Valid m ∧ size m = n ∧ hookLength m = k} ≃ DiagramHook k n where
  toFun x := ⟨(⟨rows x.val, ((valid_iff _).mp x.property.1).1,
    (rows_sum _).trans x.property.2.1⟩, x.val.above.length, x.val.col),
    marked_cell _ x.property.1, (hookAt_rows _ x.property.1).trans x.property.2.2⟩
  invFun x := by
    rcases x with ⟨⟨⟨xs, hx, hn⟩, i,j⟩, hc, hk⟩
    let m := atCell xs i j
    have hr : rows m = xs := recover_rows hc
    have hi : m.above.length = i := recover_index hc
    have hv : Valid m := by
      refine (valid_iff m).mpr ⟨hr ▸ hx, ?_⟩
      obtain ⟨w, hw, hj⟩ := hc
      exact (show j < xs[i]?.getD 0 by simpa [hw] using hj)
    refine ⟨m, hv, (rows_sum m).symm.trans (hr ▸ hn), ?_⟩
    rw [← hookAt_rows m hv, hr, hi]
    exact hk
  left_inv x := Subtype.ext (atCell_rows x.val)
  right_inv x := by
    rcases x with ⟨⟨⟨xs, hx, hn⟩, i,j⟩, hc, hk⟩
    exact Subtype.ext (Prod.ext (Subtype.ext (recover_rows hc)) (Prod.ext (recover_index hc) rfl))

/-- Separate the first column from every other column in the defect classification. -/
private def edgeEquiv (n d : ℕ) :
    {m : MarkedCell // Valid m ∧ size m = n ∧ defect m = d} ≃ Edge n d true ⊕ Edge n d false where
  toFun x := if h : x.val.col = 0 then
    Sum.inl ⟨x.val, x.property.1, x.property.2.1, x.property.2.2, by simp [h]⟩
    else Sum.inr ⟨x.val, x.property.1, x.property.2.1, x.property.2.2, by simp [h]⟩
  invFun
    | .inl x => ⟨x.val, x.property.1, x.property.2.1, x.property.2.2.1⟩
    | .inr x => ⟨x.val, x.property.1, x.property.2.1, x.property.2.2.1⟩
  left_inv x := by
    by_cases h : x.val.col = 0 <;> simp only [h, ↓reduceDIte]
  right_inv x := by
    cases x with
    | inl x =>
      have h : x.val.col = 0 := of_decide_eq_true x.property.2.2.2
      simp only [h, ↓reduceDIte]
      rfl
    | inr x =>
      have h : x.val.col ≠ 0 := of_decide_eq_false x.property.2.2.2
      simp only [h, ↓reduceDIte]
      rfl

private theorem card_of_edge_counts {k n d a b : ℕ} (hn : k + d = n)
    (ha : Nat.card (Edge n d true) = a) (hb : Nat.card (Edge n d false) = b)
    (hapos : 0 < a) (hbpos : 0 < b) :
    Nat.card {m : MarkedCell // Valid m ∧ size m = n ∧ hookLength m = k} = a + b := by
  have := Nat.finite_of_card_ne_zero (α := Edge n d true) (by omega)
  have := Nat.finite_of_card_ne_zero (α := Edge n d false) (by omega)
  let e := Equiv.subtypeEquivRight (p := fun m : MarkedCell => Valid m ∧ size m = n ∧ hookLength m = k)
      (q := fun m : MarkedCell => Valid m ∧ size m = n ∧ defect m = d) (by
    intro m
    constructor <;> rintro ⟨hm, hs, hv⟩ <;> refine ⟨hm, hs, ?_⟩ <;>
      have := hookLength_add_defect m hm <;> omega)
  rw [Nat.card_congr (e.trans (edgeEquiv n d)), Nat.card_sum, ha, hb]

/-! ## The conjugate partition -/

private theorem transposeHeadBound {xs : List ℕ} (h : xs.Pairwise (· ≥ ·)) :
    ∀ a ∈ xs, a ≤ xs.headD 0 := by
  cases xs with
  | nil => simp
  | cons w ws =>
    simpa only [List.headD_cons, List.forall_mem_cons, le_refl, true_and]
      using And.intro (Nat.le_refl w) (List.pairwise_cons.mp h).1

private theorem transposeHeightZero {xs : List ℕ} {j : ℕ} (h : ∀ a ∈ xs, a ≤ j) :
    columnHeight xs j = 0 := by
  have he : xs.filter (fun a => decide (j < a)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simpa using (Nat.not_lt.mpr (h a ha))
  simp [columnHeight, he]

private theorem transposeHeightCons (a : ℕ) (xs : List ℕ) (j : ℕ) :
    columnHeight (a :: xs) j = (if j < a then 1 else 0) + columnHeight xs j := by
  by_cases h : j < a <;> simp [columnHeight, h, Nat.add_comm]

private theorem transposeHeightCell {xs : List ℕ} (h : xs.Pairwise (· ≥ ·)) (i j : ℕ) :
    i < columnHeight xs j ↔ Cell xs i j := by
  induction xs generalizing i with
  | nil => simp [columnHeight, Cell]
  | cons a xs ih =>
    rcases List.pairwise_cons.mp h with ⟨ha, ht⟩
    rw [transposeHeightCons]
    by_cases hj : j < a
    · cases i with
      | zero => simp [Cell, hj]
      | succ i =>
        simpa only [ite_eq_left hj, Nat.one_add, Nat.succ_lt_succ_iff, Cell,
          List.getElem?_cons_succ] using ih ht i
    · have hz := transposeHeightZero (xs := xs) (j := j)
          (fun b hb => (ha b hb).trans (Nat.le_of_not_gt hj))
      cases i with
      | zero => simp [Cell, hj, hz]
      | succ i => simpa [Cell, hj, hz] using ih ht i

/-- Conjugation exchanges the row and column indices of every cell. -/
theorem conjugate_cell_iff {xs : List ℕ} (h : Good xs) (i j : ℕ) :
    Cell (conjugate xs) j i ↔ Cell xs i j := by
  rw [← transposeHeightCell h.1]
  by_cases hj : j < xs.headD 0
  · simp only [Cell, conjugate, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq, exists_eq_left']
  · have hz := transposeHeightZero (xs := xs) (j := j)
          (fun b hb => (transposeHeadBound h.1 b hb).trans (Nat.le_of_not_gt hj))
    have hn : (conjugate xs)[j]? = none := List.getElem?_eq_none (by simpa [conjugate] using Nat.le_of_not_gt hj)
    simp [Cell, hz, hn]

private theorem transposeHeightAnti (xs : List ℕ) {i j : ℕ} (h : i < j) :
    columnHeight xs j ≤ columnHeight xs i := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [transposeHeightCons, transposeHeightCons]
    split <;> split <;> omega

private theorem transposeIndicator (a cap : ℕ) :
    ((List.range cap).map (fun j => if j < a then 1 else 0)).sum = min cap a := by
  induction cap with
  | zero => simp
  | succ cap ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero]
    split <;> omega

private theorem transposeSum {xs : List ℕ} {cap : ℕ} (h : ∀ a ∈ xs, a ≤ cap) :
    ((List.range cap).map (columnHeight xs)).sum = xs.sum := by
  induction xs with
  | nil =>
    change ((List.range cap).map (fun _ => (0 : ℕ))).sum = 0
    simp
  | cons a xs ih =>
    have ha := h a (by simp)
    simp only [List.sum_cons]
    change ((List.range cap).map (fun j => columnHeight (a :: xs) j)).sum = a + xs.sum
    simp_rw [transposeHeightCons]
    rw [List.sum_map_add, transposeIndicator, Nat.min_eq_right ha,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The conjugate has weakly decreasing positive parts and the original size. -/
theorem conjugate_partition {xs : List ℕ} (h : Good xs) :
    (conjugate xs).Pairwise (· ≥ ·) ∧
    (∀ a ∈ conjugate xs, 0 < a) ∧ (conjugate xs).sum = xs.sum := by
  refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun hij => transposeHeightAnti xs hij)),
    ?_, transposeSum (transposeHeadBound h.1)⟩
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  have hj' := List.mem_range.mp hj
  apply (transposeHeightCell h.1 0 j).mpr
  cases xs with
  | nil => simp at hj'
  | cons w ws => exact ⟨w, rfl, hj'⟩

#print axioms conjugate_cell_iff
#print axioms conjugate_partition

/-! ## Finite enumeration and minimality -/

/-- Select the next odd row up to the previous width and the remaining total. -/
private def diagrams : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, n => if n = 0 then [[]] else []
  | fuel+1, cap, n =>
    if n = 0 then [[]] else
    ((List.range (min cap n + 1)).filter (fun a => a % 2 = 1)).flatMap
      (fun a => (diagrams fuel a (n-a)).map (a :: ·))

private theorem diagrams_complete {xs : List ℕ} (hg : Good xs) {fuel cap : ℕ}
    (hf : xs.sum ≤ fuel) (hc : ∀ a ∈ xs, a ≤ cap) :
    xs ∈ diagrams fuel cap xs.sum := by
  induction fuel generalizing xs cap with
  | zero =>
    cases xs with
    | nil => simp [diagrams]
    | cons a as =>
      have := hg.2 a (by simp)
      simp only [List.sum_cons] at hf
      omega
  | succ fuel ih =>
    cases xs with
    | nil => simp [diagrams]
    | cons a as =>
      have ha := hg.2 a (by simp)
      have hac := hc a (by simp)
      have hp : 0 < a := by omega
      simp only [List.sum_cons] at hf ⊢
      have hn : a + as.sum ≠ 0 := by omega
      simp only [diagrams, hn, ↓reduceIte]
      apply List.mem_flatMap.mpr
      refine ⟨a, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using ha⟩, ?_⟩
      apply List.mem_map.mpr
      refine ⟨as, ?_, rfl⟩
      rw [Nat.add_sub_cancel_left]
      exact ih (xs := as) (cap := a) ⟨hg.1.tail, fun b hb => hg.2 b (by simp [hb])⟩
        (by omega) (List.pairwise_cons.mp hg.1).1

/-- Enumerate every column of the top row, then every mark in the tail diagram. -/
private def marks : List ℕ → List MarkedCell
  | [] => []
  | w :: ws => (List.range w).map (fun j => ⟨[], w, ws, j⟩) ++
      (marks ws).map (fun m => {m with above := w :: m.above})

private theorem marks_complete (as : List ℕ) (w : ℕ) (ws : List ℕ) (j : ℕ) (hj : j < w) :
    (⟨as,w,ws,j⟩ : MarkedCell) ∈ marks (as ++ w :: ws) := by
  induction as with
  | nil => exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  | cons a as ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

private instance (xs : List ℕ) : Decidable (Good xs) :=
  inferInstanceAs (Decidable (xs.Pairwise (· ≥ ·) ∧ ∀ a ∈ xs, a % 2 = 1))
private instance (m : MarkedCell) : Decidable (Valid m) :=
  decidable_of_iff _ (valid_iff m).symm

private def witnesses (k n : ℕ) : Finset MarkedCell :=
  (((diagrams n n n).flatMap marks).filter (fun m =>
    decide (hookLength m = k ∧ size m = n ∧ Valid m))).toFinset

private theorem witnesses_mem (k n : ℕ) (m : MarkedCell) :
    m ∈ witnesses k n ↔ Valid m ∧ size m = n ∧ hookLength m = k := by
  simp only [witnesses, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h, hn, hv⟩
    exact ⟨hv, hn, h⟩
  · rintro ⟨hv, hn, h⟩
    refine ⟨?_, h, hn, hv⟩
    apply List.mem_flatMap.mpr
    have hs : (rows m).sum = n := (rows_sum m).trans hn
    obtain ⟨hg, hj⟩ := (valid_iff m).mp hv
    refine ⟨rows m, ?_, marks_complete _ _ _ _ hj⟩
    rw [← hs]
    exact diagrams_complete hg le_rfl (fun a ha => List.single_le_sum (fun x _ => Nat.zero_le x) a ha)

/-- Number of marked hooks of length k over all odd partitions of n. -/
def o (k n : ℕ) := (witnesses k n).card

theorem o_eq_card (k n : ℕ) :
    o k n = Nat.card {m : MarkedCell // Valid m ∧ size m = n ∧ hookLength m = k} := by
  let e := Equiv.subtypeEquivRight (witnesses_mem k n)
  calc
    o k n = Nat.card ↥(witnesses k n) := by simp [o, Nat.card_eq_fintype_card]
    _ = _ := Nat.card_congr e

theorem o_eq_zero_of_gt (k n : ℕ) (h : n < k) : o k n = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨hv, hn, hk⟩ := (witnesses_mem k n m).mp hm
  have := hookLength_add_defect m hv
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem minimality (k n : ℕ) (hk : 8 ≤ k) (he : Even k) (hn : n < 13)
    (hne : n ≠ k + 1) : o (k + 1) n ≤ o k n := by
  by_cases h : n < k
  · rw [o_eq_zero_of_gt k n h, o_eq_zero_of_gt (k + 1) n (by omega)]
  · obtain ⟨j, hj⟩ := he
    have hj1 : 4 ≤ j := by omega
    have hj2 : j ≤ 6 := by omega
    interval_cases j <;> subst k <;> interval_cases n <;>
      first | omega | decide +kernel

/-! ## Marks in the first column -/

private def leftOnes (r : ℕ) := List.replicate r 1

@[simp] private theorem leftSum (r : ℕ) : (leftOnes r).sum = r := by
  simp [leftOnes]

@[simp] private theorem leftOver (r : ℕ) : overhang (leftOnes r) 0 = 0 := by
  simp [leftOnes, overhang]

private theorem leftMem {a r : ℕ} (h : a ∈ leftOnes r) : a = 1 :=
  (List.mem_replicate.mp h).2

@[simp] private theorem leftGood (r : ℕ) : Good (leftOnes r) := by
  constructor
  · exact List.pairwise_replicate.mpr (Or.inr (by decide))
  · intro a ha
    simp [leftMem ha]

private theorem leftAll {xs : List ℕ} (h : ∀ a ∈ xs, a = 1) :
    xs = leftOnes xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons, leftOnes, List.replicate_succ]
    exact congrArg₂ List.cons (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

/-- With at most three boxes outside a first-column hook, lower rows consist of
ones, possibly preceded by a single three. -/
private theorem leftSmall {xs : List ℕ} (h : Good xs) (bound : overhang xs 0 ≤ 3) :
    (∃ r, xs = leftOnes r ∧ overhang xs 0 = 0) ∨
    (∃ r, xs = 3 :: leftOnes r ∧ overhang xs 0 = 2) := by
  induction xs with
  | nil => exact Or.inl ⟨0, rfl, rfl⟩
  | cons a xs ih =>
    obtain ⟨hp, ho⟩ := h
    have ha := ho a (by simp)
    have pos : 0 < a := by omega
    have he : overhang (a :: xs) 0 = a - 1 + overhang xs 0 := by simp [overhang, pos]
    have hs : Good xs := ⟨hp.tail, fun b hb => ho b (by simp [hb])⟩
    rcases ih hs (by omega) with ⟨r, hr, hv⟩ | ⟨r, hr, hv⟩
    · have hor : a = 1 ∨ a = 3 := by omega
      rcases hor with rfl | rfl
      · exact Or.inl ⟨r+1, by simp [hr, leftOnes, List.replicate_succ], by omega⟩
      · exact Or.inr ⟨r, by rw [hr], by omega⟩
    · have h3 := (List.pairwise_cons.mp hp).1 3 (by simp [hr])
      omega

private theorem leftAbove {xs : List ℕ} (h : Good xs) (bound : xs.sum ≤ 3) :
    xs = leftOnes xs.sum ∨ xs = [3] := by
  by_cases hall : ∀ a ∈ xs, a = 1
  · have he := leftAll hall
    have hh := congrArg List.sum he
    simp only [leftSum] at hh
    exact Or.inl (by rw [hh]; exact he)
  · right
    cases xs with
    | nil => simp at hall
    | cons a xs =>
      have ha := h.2 a (by simp)
      have h3 : 3 ≤ a := by
        by_contra! hh
        apply hall
        intro b hb
        have hb' := h.2 b hb
        rcases List.mem_cons.mp hb with rfl | hm
        · omega
        · have := (List.pairwise_cons.mp h.1).1 b hm
          omega
      simp only [List.sum_cons] at bound
      have ea : a = 3 := by omega
      have en : xs = [] := by
        cases xs with
        | nil => rfl
        | cons b ys =>
          have := h.2 b (by simp)
          simp only [List.sum_cons] at bound
          omega
      simp [ea, en]

/-- The three first-column marks of defect three. Index zero is the all-ones column. -/
private def leftThree (t : ℕ) (i : Fin 3) : MarkedCell :=
  if i = 0 then ⟨[1,1,1], 1, leftOnes (2*t+9), 0⟩
  else if i = 1 then ⟨[3], 1, leftOnes (2*t+9), 0⟩
  else ⟨[3], 3, leftOnes (2*t+7), 0⟩

/-- At defect two, index zero marks the all-ones column. Positive indices encode
the northwest mark by its top width, twice the index plus one. -/
private def leftTwo (t : ℕ) (i : Fin (t+5)) : MarkedCell :=
  if i.val = 0 then ⟨[1,1], 1, leftOnes (2 * t + 10), 0⟩
  else ⟨[], 2*i.val+1, 3 :: leftOnes (2*t+9-2*i.val), 0⟩

private theorem leftCases {t d : ℕ} (hd : d = 2 ∨ d = 3)
    (m : Edge (2 * t + 13) d true) :
    (d = 3 ∧ ∃ i, leftThree t i = m.val) ∨
    (d = 2 ∧ ∃ i, leftTwo t i = m.val) := by
  obtain ⟨⟨as, w, bs, j⟩, hv, hn, hh, hj⟩ := m
  obtain ⟨ga, gb, hw, hab, hba, _⟩ := hv
  simp only [decide_eq_true_eq] at hj
  change j = 0 at hj
  subst j
  change as.sum + w + bs.sum = 2 * t + 13 at hn
  change as.sum + 0 + overhang bs 0 = d at hh
  change ∀ a ∈ as, w ≤ a at hab
  change ∀ b ∈ bs, b ≤ w at hba
  change w % 2 = 1 at hw
  change Good as at ga
  change Good bs at gb
  rcases leftSmall gb (by omega) with ⟨r, rfl, _⟩ | ⟨r, rfl, _⟩
  · simp only [leftOver, Nat.add_zero] at hh
    simp only [leftSum] at hn
    rcases leftAbove ga (by omega) with he | rfl
    · rw [hh] at he
      rcases hd with rfl | rfl
      · change as = [1,1] at he
        subst as
        have := hab 1 (by simp)
        have ew : w = 1 := by omega
        subst w
        right
        refine ⟨rfl, 0, ?_⟩
        simp only [List.sum_cons, List.sum_nil] at hn
        have er : r = 2 * t + 10 := by omega
        simp [leftTwo, er]
      · change as = [1,1,1] at he
        subst as
        have := hab 1 (by simp)
        have ew : w = 1 := by omega
        subst w
        left
        refine ⟨rfl, 0, ?_⟩
        simp only [List.sum_cons, List.sum_nil] at hn
        have er : r = 2*t+9 := by omega
        simp [leftThree, er]
    · simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hn hh
      have ed : d = 3 := by omega
      left
      have := hab 3 (by simp)
      have ew : w = 1 ∨ w = 3 := by omega
      rcases ew with rfl | rfl
      · refine ⟨ed, 1, ?_⟩
        have er : r = 2*t+9 := by omega
        simp [leftThree, er]
      · refine ⟨ed, 2, ?_⟩
        have er : r = 2*t+7 := by omega
        simp [leftThree, er]
  · have hw3 := hba 3 (by simp)
    have hea : as = [] := by
      cases as with
      | nil => rfl
      | cons a xs =>
        have := hab a (by simp)
        simp only [List.sum_cons] at hh
        omega
    subst as
    simp only [List.sum_nil, Nat.zero_add] at hh hn
    simp only [List.sum_cons, leftSum] at hn
    right
    have ed : d = 2 := by omega
    refine ⟨ed, ⟨w/2, by omega⟩, ?_⟩
    have hw0 : w/2 ≠ 0 := by omega
    have hw' : 2*(w/2)+1 = w := by omega
    have hr : 2*t+9-2*(w/2) = r := by omega
    simp [leftTwo, hw0, hw', hr]

private theorem leftBound (r w : ℕ) (hw : 1 ≤ w) : ∀ a ∈ leftOnes r, a ≤ w := by
  intro a ha
  rw [leftMem ha]
  exact hw

@[simp] private theorem leftGoodThree (r : ℕ) : Good (3 :: leftOnes r) := by
  exact ⟨List.pairwise_cons.mpr ⟨leftBound r 3 (by decide), (leftGood r).1⟩, by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · decide
    · exact (leftGood r).2 b hb⟩

@[simp] private theorem leftOverThree (r : ℕ) : overhang (3 :: leftOnes r) 0 = 2 := by
  change 2 + overhang (leftOnes r) 0 = 2
  simp

private theorem leftThreeMem (t : ℕ) (i : Fin 3) :
    Valid (leftThree t i) ∧ size (leftThree t i) = 2 * t + 13 ∧
    defect (leftThree t i) = 3 ∧ decide ((leftThree t i).col = 0) = true := by
  fin_cases i <;>
    refine ⟨⟨?_, leftGood _, ?_, ?_, leftBound _ _ ?_, ?_⟩,
      ?_, ?_, rfl⟩ <;> simp [leftThree, Good, size, defect] <;> omega

private theorem leftTwoMem (t : ℕ) (i : Fin (t+5)) :
    Valid (leftTwo t i) ∧ size (leftTwo t i) = 2 * t + 13 ∧
    defect (leftTwo t i) = 2 ∧ decide ((leftTwo t i).col = 0) = true := by
  by_cases hi : i.val = 0
  · simp only [leftTwo, ite_eq_left hi]
    refine ⟨⟨?_, leftGood _, ?_, ?_, leftBound _ _ ?_, ?_⟩,
      ?_, ?_, rfl⟩ <;> simp [Good, size, defect]
    omega
  · simp only [leftTwo, ite_eq_right hi]
    have hib := i.isLt
    refine ⟨⟨by simp [Good], leftGoodThree _, ?_, by simp, ?_, ?_⟩, ?_, ?_, rfl⟩
    · change (2*i.val+1) % 2 = 1
      omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · change 3 ≤ 2*i.val+1
        omega
      · exact leftBound _ _ (by omega : 1 ≤ 2*i.val+1) a ha
    · change 0 < 2*i.val+1
      omega
    · simp [size]
      omega
    · simp [defect]

theorem left_counts (t : ℕ) :
    Nat.card (Edge (2 * t + 13) 3 true) = 3 ∧ Nat.card (Edge (2 * t + 13) 2 true) = t+5 := by
  constructor
  · let f (i : Fin 3) : Edge (2 * t + 13) 3 true := ⟨leftThree t i, leftThreeMem t i⟩
    have hi : Function.Injective f := by
      intro i j h
      have he : leftThree t i = leftThree t j := congrArg Subtype.val h
      fin_cases i <;> fin_cases j <;> simp_all [leftThree]
    have hs : Function.Surjective f := by
      intro m
      rcases leftCases (Or.inr rfl) m with ⟨_, i, hi⟩ | ⟨h, _⟩
      · exact ⟨i, Subtype.ext hi⟩
      · omega
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩), Nat.card_fin]
  · let f (i : Fin (t+5)) : Edge (2 * t + 13) 2 true := ⟨leftTwo t i, leftTwoMem t i⟩
    have hi : Function.Injective f := by
      intro i j h
      have hw := congrArg (fun m : Edge (2 * t + 13) 2 true => m.val.width) h
      change (leftTwo t i).width = (leftTwo t j).width at hw
      apply Fin.ext
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
        simp [leftTwo, hi, hj] at hw <;> omega
    have hs : Function.Surjective f := by
      intro m
      rcases leftCases (Or.inl rfl) m with ⟨h, _⟩ | ⟨_, i, hi⟩
      · omega
      · exact ⟨i, Subtype.ext hi⟩
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩), Nat.card_fin]

/-! ## Marks in later columns -/

private theorem topCost {a j : ℕ} (ha : a % 2 = 1) (hj : 0 < j) :
    0 < a - (if j < a then 1 else 0) ∧
    (a - (if j < a then 1 else 0) ≤ 1 → a = 1) := by
  split <;> omega

/-- A positive column leaves at least one box outside the hook per lower row.
The defect budget and odd row widths determine the two possible shapes. -/
private theorem topClass {t d : ℕ} (hd : d ≤ 3) (m : Edge (2 * t + 13) d false) :
    m.val = ⟨[], 2 * t + 13, [], d⟩ ∨
    (d = 3 ∧ m.val = ⟨[], 2*t+11, [1, 1], 1⟩) := by
  rcases m with ⟨⟨as, w, bs, j⟩, hv, hs, hf, he⟩
  change decide (j = 0) = false at he
  have hj : 0 < j := by simpa using (Nat.pos_of_ne_zero (of_decide_eq_false he))
  rcases hv with ⟨_, hbs, hw, has, _, hjw⟩
  change j < w at hjw
  change w % 2 = 1 at hw
  change ∀ a ∈ as, w ≤ a at has
  change as.sum + w + bs.sum = 2 * t + 13 at hs
  change as.sum + j + overhang bs j = d at hf
  cases as with
  | cons a as =>
    have ha := has a (by simp)
    simp only [List.sum_cons] at hf
    omega
  | nil =>
    simp only [List.sum_nil, Nat.zero_add] at hf hs
    rcases hbs with ⟨_, odd⟩
    change ∀ a ∈ bs, a % 2 = 1 at odd
    cases bs with
    | nil =>
      simp [overhang] at hs hf
      subst w
      subst d
      exact Or.inl (by simp [overhang])
    | cons a bs =>
      have ha := odd a (by simp)
      have hca := topCost ha hj
      cases bs with
      | nil =>
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hs
        omega
      | cons b bs =>
        have hb := odd b (by simp)
        have hcb := topCost hb hj
        cases bs with
        | cons c cs =>
          have hc := topCost (odd c (by simp)) hj
          simp only [overhang, List.map_cons, List.sum_cons] at hf
          omega
        | nil =>
          simp only [overhang, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero] at hf
          have ea : a = 1 := hca.2 (by omega)
          have eb : b = 1 := hcb.2 (by omega)
          subst a
          subst b
          simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hs
          have ej : j = 1 := by omega
          have ed : d = 3 := by omega
          have ew : w = 2*t+11 := by omega
          exact Or.inr ⟨ed, by subst w; subst j; rfl⟩

private def topSingle (t d : ℕ) (hd : d = 2 ∨ d = 3) : Edge (2 * t + 13) d false :=
  ⟨⟨[], 2 * t + 13, [], d⟩, by
    rcases hd with rfl | rfl <;> simp [Valid, Good, size, defect, overhang]⟩

private def topDouble (t : ℕ) : Edge (2 * t + 13) 3 false :=
  ⟨⟨[], 2*t+11, [1, 1], 1⟩, by
    simp [Valid, Good, size, defect, overhang]⟩

/-- At positive column, defect three gives two shapes and defect two gives one. -/
theorem top_counts (t : ℕ) :
    Nat.card (Edge (2 * t + 13) 3 false) = 2 ∧ Nat.card (Edge (2 * t + 13) 2 false) = 1 := by
  constructor
  · let e : Bool ≃ Edge (2 * t + 13) 3 false := {
      toFun := fun b => if b then topDouble t else topSingle t 3 (Or.inr rfl)
      invFun := fun m => decide (m.val.col = 1)
      left_inv := by intro b; cases b <;> rfl
      right_inv := by
        intro m
        rcases topClass (by decide) m with h | ⟨_, h⟩ <;>
          apply Subtype.ext <;> simp [h, topSingle, topDouble] }
    simpa using (Nat.card_congr e.symm)
  · let e : Unit ≃ Edge (2 * t + 13) 2 false := {
      toFun := fun _ => topSingle t 2 (Or.inl rfl)
      invFun := fun _ => ()
      left_inv := by intro u; cases u; rfl
      right_inv := by
        intro m
        rcases topClass (by decide) m with h | ⟨h, _⟩
        · exact Subtype.ext h.symm
        · contradiction }
    simpa using (Nat.card_congr e.symm)

/-! ## The diagonal counts and the counterexample -/

/-- The computational total counts precisely the standard hooks in all odd-part diagrams. -/
theorem o_eq_diagram_card (k n : ℕ) : o k n = Nat.card (DiagramHook k n) :=
  (o_eq_card k n).trans (Nat.card_congr (diagramEquiv k n))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Exact diagonal totals, with no upper bound on the even parameter. -/
theorem diagonal_counts (k : ℕ) (he : Even k) (hk : 8 ≤ k) :
    o k (k + 3) = 5 ∧ o (k + 1) (k + 3) = k / 2 + 1 := by
  by_cases h8 : k = 8
  · subst k
    decide +kernel
  obtain ⟨s, hs⟩ := he
  let t := s - 5
  have hparam : k = 2 * t + 10 := by dsimp [t]; omega
  have hsize : k + 3 = 2 * t + 13 := by omega
  obtain ⟨hl3, hl2⟩ := left_counts t
  obtain ⟨ht3, ht2⟩ := top_counts t
  rw [hsize, o_eq_card, o_eq_card]
  constructor
  · exact card_of_edge_counts (by omega : k + 3 = 2 * t + 13) hl3 ht3 (by decide) (by decide)
  · have hc := card_of_edge_counts (by omega : (k + 1) + 2 = 2 * t + 13) hl2 ht2
        (by omega) (by decide)
    omega

theorem infinite_counterexamples (k : ℕ) (he : Even k) (hk : 10 ≤ k) :
    o k (k + 3) < o (k + 1) (k + 3) := by
  obtain ⟨h, h'⟩ := diagonal_counts k he (by omega)
  omega

theorem smallest_counterexample : o 10 13 = 5 ∧ o 11 13 = 6 ∧ o 10 13 < o 11 13 := by
  obtain ⟨h, h'⟩ := diagonal_counts 10 (by decide) (by decide)
  exact ⟨h, h', infinite_counterexamples 10 (by decide) (by decide)⟩

/-- Conjecture 1.7 allows every nonnegative size except k + 1. -/
theorem conjecture_1_7_false :
    ¬ (∀ k : ℕ, Even k → 8 ≤ k → ∀ n : ℕ, n ≠ k + 1 → o (k + 1) n ≤ o k n) := by
  intro claim
  exact (Nat.not_le_of_gt smallest_counterexample.2.2)
    (claim 10 (by decide) (by decide) 13 (by decide))

#print axioms valid_iff
#print axioms rows_sum
#print axioms marked_cell
#print axioms conjugate_at_cell
#print axioms hookLength_positive
#print axioms hookAt_rows
#print axioms o_eq_zero_of_gt
#print axioms hookLength_formula
#print axioms hookLength_add_defect
#print axioms o_eq_card
#print axioms o_eq_diagram_card
#print axioms minimality
#print axioms left_counts
#print axioms top_counts
#print axioms diagonal_counts
#print axioms infinite_counterexamples
#print axioms smallest_counterexample
#print axioms conjecture_1_7_false

end QuZang2026
