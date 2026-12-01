import Mathlib.Data.Finset.NAry
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Order.Interval.Finset.Nat

/-! # Sum-dominant subsets of an interval -/

namespace Chu2020MSTD

open Finset

/-- The ordinary sumset, allowing a summand to be repeated. -/
def sumset (A : Finset ℕ) := Finset.image₂ (· + ·) A A

/-- Differences are taken in the integers. -/
def diffset (A : Finset ℕ) := Finset.image₂ (fun (a b : ℕ) => (a : ℤ) - (b : ℤ)) A A

/-- A finite set has more sums than differences. -/
def IsMSTD (A : Finset ℕ) := (diffset A).card < (sumset A).card

private def fringe (w : ℕ) (L R : Finset ℕ) :=
  (range w).filter (fun t => t ∈ image₂ (· + ·) L R)

private def low (w : ℕ) (S : Finset ℕ) := (range w).filter (· ∈ S)

private def reflected (m : ℕ) (S : Finset ℕ) := S.image (m - ·)

private theorem mem_reflected {m x : ℕ} {A : Finset ℕ} (hA : A ⊆ range (m+1))
    (hx : x ≤ m) : x ∈ reflected m A ↔ m-x ∈ A := by
  constructor
  · rintro h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    have := mem_range.mp (hA ha)
    simpa [Nat.sub_sub_self (by omega : a ≤ m)] using ha
  · intro h
    exact mem_image.mpr ⟨m-x, h, by omega⟩

private theorem reflected_sub {m : ℕ} (A : Finset ℕ) :
    reflected m A ⊆ range (m+1) := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (by omega)

private theorem reflected_twice {m : ℕ} {A : Finset ℕ} (ha : A ⊆ range (m+1)) :
    reflected m (reflected m A) = A := by
  ext x
  by_cases hx : x ≤ m
  · rw [mem_reflected (reflected_sub A) hx, mem_reflected ha (by omega)]
    rw [Nat.sub_sub_self hx]
  · exact iff_of_false (fun h => hx (by have := mem_range.mp (reflected_sub _ h); omega))
      (fun h => hx (by have := mem_range.mp (ha h); omega))

private theorem card_reflected {m : ℕ} {A : Finset ℕ} (ha : A ⊆ range (m+1)) :
    (reflected m A).card = A.card := by
  apply card_image_of_injOn
  intro x hx y hy h
  have := mem_range.mp (ha hx)
  have := mem_range.mp (ha hy)
  change m-x = m-y at h
  omega

private theorem split_card {m w : ℕ} (hw : 2*w ≤ m+1) {S : Finset ℕ}
    (hs : S ⊆ range (m+1)) :
    S.card = (low w S).card + (S ∩ Icc w (m-w)).card + (low w (reflected m S)).card := by
  let B := low w S
  let C := S ∩ Icc w (m-w)
  let D := low w (reflected m S)
  have bmem {x} : x ∈ B ↔ x < w ∧ x ∈ S := by simp [B, low]
  have cmem {x} : x ∈ C ↔ x ∈ S ∧ w ≤ x ∧ x ≤ m-w := by simp [C]
  have dmem {x} : x ∈ D ↔ x < w ∧ x ∈ reflected m S := by simp [D, low]
  have dsub : D ⊆ range (m+1) := by
    intro x hx
    exact reflected_sub _ (dmem.mp hx).2
  have decomp : S = (B ∪ C) ∪ reflected m D := by
    ext x
    by_cases hx : x ≤ m
    · simp only [mem_union, bmem, cmem, mem_reflected dsub hx, dmem,
        mem_reflected hs (Nat.sub_le _ _), Nat.sub_sub_self hx]
      by_cases h : x ∈ S <;> simp [h]; omega
    · apply iff_of_false
      · intro h
        have := mem_range.mp (hs h)
        omega
      · intro h
        rcases mem_union.mp h with h | h
        · rcases mem_union.mp h with h | h
          · have := mem_range.mp (hs (bmem.mp h).2)
            omega
          · have := mem_range.mp (hs (cmem.mp h).1)
            omega
        · have := mem_range.mp (reflected_sub _ h)
          omega
  have bc : Disjoint B C := by
    refine disjoint_left.mpr fun x hb hc => ?_
    have := (bmem.mp hb).1
    have := (cmem.mp hc).2.1
    omega
  have bcd : Disjoint (B ∪ C) (reflected m D) := by
    refine disjoint_left.mpr fun x h hd => ?_
    have hx := mem_range.mp (reflected_sub _ hd)
    have hh := (dmem.mp ((mem_reflected dsub (by omega)).mp hd)).1
    rcases mem_union.mp h with h | h
    · have := (bmem.mp h).1
      omega
    · have := (cmem.mp h).2.2
      omega
  calc
    S.card = ((B ∪ C) ∪ reflected m D).card := congrArg card decomp
    _ = _ := by rw [card_union_of_disjoint bcd, card_union_of_disjoint bc, card_reflected dsub]


private theorem pairSum_bound {m : ℕ} {A B : Finset ℕ}
    (ha : A ⊆ range (m+1)) (hb : B ⊆ range (m+1)) :
    image₂ (· + ·) A B ⊆ range (2*m+1) := by
  intro x hx
  obtain ⟨a, ha', b, hb', rfl⟩ := mem_image₂.mp hx
  have := mem_range.mp (ha ha')
  have := mem_range.mp (hb hb')
  exact mem_range.mpr (by omega)

/-- Reflection of a sum exchanges the two ends of the sum interval. -/
private theorem reflect_pairSum {m : ℕ} {A B : Finset ℕ}
    (ha : A ⊆ range (m+1)) (hb : B ⊆ range (m+1)) :
    reflected (2*m) (image₂ (· + ·) A B) =
      image₂ (· + ·) (reflected m A) (reflected m B) := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    obtain ⟨a, ha', b, hb', rfl⟩ := mem_image₂.mp hs
    have := mem_range.mp (ha ha')
    have := mem_range.mp (hb hb')
    exact mem_image₂.mpr ⟨m-a, mem_image_of_mem _ ha', m-b, mem_image_of_mem _ hb', by omega⟩
  · intro hx
    obtain ⟨_, ha', _, hb', rfl⟩ := mem_image₂.mp hx
    obtain ⟨a, hasa, rfl⟩ := mem_image.mp ha'
    obtain ⟨b, hasb, rfl⟩ := mem_image.mp hb'
    have := mem_range.mp (ha hasa)
    have := mem_range.mp (hb hasb)
    exact mem_image.mpr ⟨a+b, mem_image₂.mpr ⟨a, hasa, b, hasb, rfl⟩, by omega⟩

private theorem low_pairSum {w : ℕ} (A B : Finset ℕ) :
    low w (image₂ (· + ·) A B) = fringe w (low w A) (low w B) := by
  ext t
  constructor
  · intro hx
    obtain ⟨ht,hs⟩ := mem_filter.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_image₂.mp hs
    have ht' := mem_range.mp ht
    exact mem_filter.mpr ⟨ht, mem_image₂.mpr
      ⟨a,mem_filter.mpr ⟨mem_range.mpr (by omega), ha⟩,
       b,mem_filter.mpr ⟨mem_range.mpr (by omega), hb⟩,rfl⟩⟩
  · intro hx
    obtain ⟨ht,hs⟩ := mem_filter.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_image₂.mp hs
    exact mem_filter.mpr ⟨ht, mem_image₂.mpr ⟨a,(mem_filter.mp ha).2,b,(mem_filter.mp hb).2,rfl⟩⟩

private def shiftedDiff (m : ℕ) (A : Finset ℕ) := image₂ (· + ·) A (reflected m A)

private theorem card_shiftedDiff {m : ℕ} {A : Finset ℕ} (ha : A ⊆ range (m+1)) :
    (diffset A).card = (shiftedDiff m A).card := by
  have he : diffset A = (shiftedDiff m A).image (fun t : ℕ => (t : ℤ) - m) := by
    ext x
    constructor
    · intro h
      obtain ⟨a, h1, b, h2, rfl⟩ := mem_image₂.mp h
      have := mem_range.mp (ha h2)
      exact mem_image.mpr ⟨a+(m-b), mem_image₂.mpr ⟨a,h1,m-b,mem_image_of_mem _ h2,rfl⟩, by omega⟩
    · intro h
      obtain ⟨t, ht, rfl⟩ := mem_image.mp h
      obtain ⟨a,h1,_,h2,rfl⟩ := mem_image₂.mp ht
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h2
      have := mem_range.mp (ha hb)
      exact mem_image₂.mpr ⟨a,h1,b,hb,by omega⟩
  rw [he]
  apply card_image_of_injective
  intro x y h
  change (x : ℤ) - m = (y : ℤ) - m at h
  omega

private theorem shiftedDiff_symm {m : ℕ} {A : Finset ℕ} (ha : A ⊆ range (m+1)) :
    reflected (2*m) (shiftedDiff m A) = shiftedDiff m A := by
  unfold shiftedDiff
  rw [reflect_pairSum ha (reflected_sub _), reflected_twice ha]
  ext t
  simp only [mem_image₂]
  constructor <;> rintro ⟨a,ha',b,hb',rfl⟩ <;> exact ⟨b,hb',a,ha',Nat.add_comm _ _⟩

/-- When at most w positions are vacant, every lower-half offset from w onwards is
realized. A missing offset t would send each occupied i ≤ t to a vacant i + m - t.
Initially this bounds t + 1 by twice the vacancy count. The two ranges then separate,
so the vacant positions and these images together already cost t + 1 vacancies. -/
private theorem middle_offset {m w t : ℕ} {A : Finset ℕ} (ha : A ⊆ range (m+1))
    (hd : m+1 ≤ A.card + w) (hm : 4*w ≤ m+1) (ht : w ≤ t) (htm : t ≤ m) :
    t ∈ shiftedDiff m A := by
  by_contra h
  let H := range (m+1) \ A
  let B := range (t+1) ∩ A
  let C := range (t+1) \ A
  let D := B.image (· + (m-t))
  have hH : H.card ≤ w := by
    dsimp [H]
    rw [card_sdiff_of_subset ha, card_range]
    omega
  have hBC : C.card + B.card = t+1 := by
    simp [C,B]
  have hC : C ⊆ H := by
    intro x hx
    obtain ⟨hx, hxa⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_range.mpr (by have := mem_range.mp hx; omega), hxa⟩
  have hD : D ⊆ H := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hit,hia⟩ := mem_inter.mp hi
    have hi' := mem_range.mp hit
    refine mem_sdiff.mpr ⟨mem_range.mpr (by omega), ?_⟩
    intro hh
    exact h (mem_image₂.mpr ⟨i,hia,m-(i+(m-t)),mem_image_of_mem _ hh,by omega⟩)
  have hDB : D.card = B.card := by
    apply card_image_of_injective
    intro a b e
    change a+(m-t) = b+(m-t) at e
    omega
  have h1 := card_le_card hC
  have h2 := card_le_card hD
  have hsep : t < m-t := by omega
  have hdis : Disjoint C D := by
    refine disjoint_left.mpr fun x hc hDx => ?_
    have hc' := mem_range.mp (mem_sdiff.mp hc).1
    obtain ⟨i,_,rfl⟩ := mem_image.mp hDx
    omega
  have h3 := card_le_card (union_subset hC hD)
  rw [card_union_of_disjoint hdis] at h3
  omega

private theorem central_differences {m w : ℕ} {A : Finset ℕ} (ha : A ⊆ range (m+1))
    (hd : m+1 ≤ A.card + w) (hm : 4*w ≤ m+1) :
    Icc w (2*m-w) ⊆ shiftedDiff m A := by
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
  by_cases h : t ≤ m
  · exact middle_offset ha hd hm ht₁ h
  · have hh : 2*m-t ∈ shiftedDiff m A := middle_offset ha hd hm (by omega) (by omega)
    rw [← shiftedDiff_symm ha]
    exact mem_image.mpr ⟨2*m-t, hh, by omega⟩


private theorem occupancy {m w : ℕ} {A : Finset ℕ} (ha : A ⊆ range (m+1))
    (hd : m+1 ≤ A.card + w) (hm : 2*w ≤ m+1) :
    w ≤ (low w A).card + (low w (reflected m A)).card := by
  have he := split_card (by omega : 2*w ≤ m+1) ha
  have hc := card_le_card (inter_subset_right (s₁ := A) (s₂ := Icc w (m-w)))
  rw [Nat.card_Icc] at hc
  omega


private def padTo (w : ℕ) (L : Finset ℕ) := L ∪ Icc w (2*w-1)

private def pad (L : Finset ℕ) := L ∪ Icc 6 11

private theorem padded_low (w : ℕ) (A : Finset ℕ) :
    low (2*w) A ⊆ padTo w (low w A) := by
  intro i hi
  obtain ⟨hi, ha⟩ := mem_filter.mp hi
  have hit := mem_range.mp hi
  by_cases h : i < w
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h, ha⟩)
  · exact mem_union_right _ (mem_Icc.mpr ⟨by omega, by omega⟩)

private theorem padded_self (w : ℕ) (A : Finset ℕ) :
    (fringe (2*w) (low (2*w) A) (low (2*w) A)).card ≤
      (fringe (2*w) (padTo w (low w A)) (padTo w (low w A))).card := by
  apply card_le_card
  intro t ht
  obtain ⟨h1,h2⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨h1, image₂_subset (padded_low w A) (padded_low w A) h2⟩

/-- Pad the outer w positions at each end with w occupied positions. This can only
add sums in the larger windows, which can be compared with the actual difference fringes. -/
private theorem padded_dominance {m w : ℕ} (hm : 2*w ≤ m) {A : Finset ℕ}
    (ha : A ⊆ range (m+1)) (hc : Icc w (2*m-w) ⊆ shiftedDiff m A) (h : IsMSTD A) :
    2 * (fringe w (low w A) (low w (reflected m A))).card + 2*w <
      (fringe (2*w) (padTo w (low w A)) (padTo w (low w A))).card +
      (fringe (2*w) (padTo w (low w (reflected m A))) (padTo w (low w (reflected m A)))).card := by
  have hs : sumset A ⊆ range (2*m+1) := pairSum_bound ha ha
  have hb : shiftedDiff m A ⊆ range (2*m+1) := pairSum_bound ha (reflected_sub _)
  have hS := split_card (by omega : 2*(2*w) ≤ 2*m+1) hs
  have hD := split_card (by omega : 2*w ≤ 2*m+1) hb
  have hmid : shiftedDiff m A ∩ Icc w (2*m-w) = Icc w (2*m-w) := inter_eq_right.mpr hc
  have hle := card_le_card (inter_subset_right (s₁ := sumset A) (s₂ := Icc (2*w) (2*m-2*w)))
  have hL := padded_self w A
  have hR := padded_self w (reflected m A)
  unfold IsMSTD at h
  rw [card_shiftedDiff ha] at h
  rw [hmid, shiftedDiff_symm ha, Nat.card_Icc] at hD
  rw [Nat.card_Icc] at hle
  simp only [sumset, reflect_pairSum ha ha, low_pairSum] at hS
  simp only [shiftedDiff, low_pairSum] at hD
  change (image₂ (· + ·) A (reflected m A)).card < (image₂ (· + ·) A A).card at h
  change ((image₂ (· + ·) A A) ∩ Icc (2*w) (2*m-2*w)).card ≤ _ at hle
  omega

private theorem central_of_positive {m w : ℕ} (hm : 2*w ≤ m) {A : Finset ℕ}
    (ha : A ⊆ range (m+1)) (hd : m+1 ≤ A.card+w)
    (hc : ∀ d : ℕ, 0 < d → d+w < m+1 → (d : ℤ) ∈ diffset A) :
    Icc w (2*m-w) ⊆ shiftedDiff m A := by
  have lo : ∀ t, w ≤ t → t ≤ m → t ∈ shiftedDiff m A := by
    intro t ht htm
    by_cases h : t = m
    · subst t
      have hp : 0 < A.card := by omega
      obtain ⟨a, haa⟩ := card_pos.mp hp
      have hax := mem_range.mp (ha haa)
      exact mem_image₂.mpr ⟨a,haa,m-a,mem_image_of_mem _ haa,by omega⟩
    · have hh := hc (m-t) (by omega) (by omega)
      obtain ⟨a,h1,b,h2,hab⟩ := mem_image₂.mp hh
      have hax := mem_range.mp (ha h1)
      exact mem_image₂.mpr ⟨b,h2,m-a,mem_image_of_mem _ h1,by omega⟩
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
  by_cases h : t ≤ m
  · exact lo t ht₁ h
  · have hh := lo (2*m-t) (by omega) (by omega)
    rw [← shiftedDiff_symm ha]
    exact mem_image.mpr ⟨2*m-t, hh, by omega⟩

private def readMask (w m : ℕ) := (range w).filter (fun i => m.testBit i)

private theorem encodeMask {A : Finset ℕ} {w : ℕ} (hs : A ⊆ range w) :
    ∃ m < 2^w, ∀ i, m.testBit i = true ↔ i ∈ A := by
  induction A using Finset.induction with
  | empty => exact ⟨0, Nat.two_pow_pos _, by simp⟩
  | insert x s hx ih =>
    obtain ⟨m, hm, he⟩ := ih ((subset_insert x s).trans hs)
    refine ⟨m ||| 2^x, Nat.or_lt_two_pow hm ?_, ?_⟩
    · exact Nat.pow_lt_pow_right (by decide) (mem_range.mp (hs (mem_insert_self ..)))
    · intro i
      simp only [Nat.testBit_or, Bool.or_eq_true, he, Nat.testBit_two_pow, decide_eq_true_eq, mem_insert]
      grind

private def lowCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w+1, m => lowCount w m + (m.testBit w).toNat

private theorem lowCount_eq (w m : ℕ) : lowCount w m = (readMask w m).card := by
  induction w with
  | zero => simp [lowCount, readMask]
  | succ w ih =>
    simp only [lowCount, ih, readMask, range_add_one, filter_insert]
    cases h : m.testBit w <;> simp [h]

private def convol (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w+1, a => (convol b w a) ||| (if a.testBit w then b <<< w else 0)

private theorem convol_bit (w a b t : ℕ) :
    (convol b w a).testBit t = true ↔ ∃ i < w, a.testBit i = true ∧ i ≤ t ∧ b.testBit (t-i) = true := by
  induction w with
  | zero => simp [convol]
  | succ w ih =>
    simp only [convol, Nat.testBit_or, Bool.or_eq_true, ih]
    have entry : (if a.testBit w then b <<< w else 0).testBit t = true ↔
        a.testBit w = true ∧ w ≤ t ∧ b.testBit (t-w) = true := by
      cases a.testBit w <;> simp [Nat.testBit_shiftLeft]
    rw [entry]
    constructor
    · rintro (⟨i, hi, hh⟩ | hh)
      · exact ⟨i, by omega, hh⟩
      · exact ⟨w, by omega, hh⟩
    · rintro ⟨i, hi, hh⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact Or.inl ⟨_,h,hh⟩
      · exact Or.inr hh

private theorem fringe_count {w a b : ℕ} {L R : Finset ℕ}
    (hl : ∀ i < w, a.testBit i = true ↔ i ∈ L)
    (hr : ∀ i < w, b.testBit i = true ↔ i ∈ R) :
    (fringe w L R).card = lowCount w (convol b w a) := by
  rw [lowCount_eq]
  congr 1
  ext t
  simp only [fringe, readMask, mem_filter, mem_range, mem_image₂, convol_bit]
  refine and_congr_right fun ht => ?_
  constructor
  · rintro ⟨i,hi,j,hj,rfl⟩
    exact ⟨i, by omega, (hl i (by omega)).2 hi, by omega, by simpa using (hr j (by omega)).2 hj⟩
  · rintro ⟨i, iw, hi, it, hj⟩
    exact ⟨i,(hl i iw).1 hi, t-i, (hr _ (by omega)).1 hj, by omega⟩

private theorem pad_bits {a : ℕ} {L : Finset ℕ} (hl : ∀ i, a.testBit i = true ↔ i ∈ L) :
    ∀ i < 12, (a ||| 4032).testBit i = true ↔ i ∈ pad L := by
  intro i hi
  have h : (4032 : ℕ).testBit i = true ↔ 6 ≤ i ∧ i ≤ 11 := by
    exact (by decide : ∀ j : Fin 12, (4032 : ℕ).testBit j.val = true ↔ 6 ≤ j.val ∧ j.val ≤ 11) ⟨i, hi⟩
  simp [pad, Nat.testBit_or, hl, h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem padded_six_bound {L R : Finset ℕ} (hl : L ⊆ range 6) (hr : R ⊆ range 6)
    (hc : 6 ≤ L.card + R.card) :
    (fringe 12 (pad L) (pad L)).card + (fringe 12 (pad R) (pad R)).card ≤ 2 * (fringe 6 L R).card + 12 := by
  obtain ⟨a,ha,al⟩ := encodeMask hl
  obtain ⟨b,hb,br⟩ := encodeMask hr
  have card_eq {s : Finset ℕ} {m : ℕ} (hs : s ⊆ range 6) (hm : ∀ i, m.testBit i = true ↔ i ∈ s) :
      lowCount 6 m = s.card := by
    rw [lowCount_eq]
    congr 1
    ext i
    simpa [readMask, hm] using (and_iff_right_of_imp (fun (h : i ∈ s) => mem_range.mp (hs h)))
  rw [fringe_count (pad_bits al) (pad_bits al), fringe_count (pad_bits br) (pad_bits br),
      fringe_count (fun i _ => al i) (fun i _ => br i)]
  have h : ∀ x : Fin 64, ∀ y : Fin 64, 6 ≤ lowCount 6 x + lowCount 6 y →
      lowCount 12 (convol (x.val ||| 4032) 12 (x.val ||| 4032)) +
      lowCount 12 (convol (y.val ||| 4032) 12 (y.val ||| 4032)) ≤
      2 * lowCount 6 (convol y 6 x) + 12 := by
    intro x
    fin_cases x <;> decide +kernel
  exact h ⟨a,ha⟩ ⟨b,hb⟩ (by simpa only [Fin.val_mk,card_eq hl al,card_eq hr br] using hc)


private theorem fringe_upper_of_central {m : ℕ} (hm : 12 ≤ m) {A : Finset ℕ}
    (ha : A ⊆ range (m+1)) (hd : m+1 ≤ A.card+6)
    (hc : Icc 6 (2*m-6) ⊆ shiftedDiff m A) : ¬ IsMSTD A := by
  intro h
  have hL : low 6 A ⊆ range 6 := filter_subset _ _
  have hR : low 6 (reflected m A) ⊆ range 6 := filter_subset _ _
  exact (Nat.not_lt_of_ge (padded_six_bound hL hR (occupancy ha hd (by omega))))
    (padded_dominance hm ha hc h)

private theorem fringe_upper {n : ℕ} (hn : 13 ≤ n) {A : Finset ℕ} (ha : A ⊆ range n)
    (hd : n ≤ A.card+6) (hc : ∀ d : ℕ, 0 < d → d+6 < n → (d : ℤ) ∈ diffset A) :
    ¬ IsMSTD A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact fringe_upper_of_central (by omega) ha hd (central_of_positive (w := 6) (by omega) ha hd hc)

private theorem large_upper {n : ℕ} (hn : 24 ≤ n) (A : Finset ℕ) (ha : A ⊆ range n)
    (hm : IsMSTD A) : A.card ≤ n-7 := by
  by_contra! h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hd : m+1 ≤ A.card+6 := by omega
  exact fringe_upper_of_central (by omega) ha hd (central_differences ha hd (by omega)) hm

/-- Use alternating edges in each path of common difference d as a matching. -/
private def matchStarts (n d : ℕ) := (range (n-d)).filter (fun i => (i / d) % 2 = 0)

private def enoughPairs (n d h : ℕ) : Prop :=
  h < (matchStarts n d).card ∧
    Disjoint (matchStarts n d) ((matchStarts n d).image (· + d))

private instance (n d h : ℕ) : Decidable (enoughPairs n d h) := by
  unfold enoughPairs
  infer_instance

private theorem matching_forces_difference {n d h : ℕ} {A : Finset ℕ} (ha : A ⊆ range n)
    (hd : n ≤ A.card + h) (good : enoughPairs n d h) : (d : ℤ) ∈ diffset A := by
  by_contra missing
  let S := matchStarts n d
  let H := range n \ A
  let T := (S ∩ A).image (· + d)
  have start (i : ℕ) (hi : i ∈ S) : i < n-d := mem_range.mp (mem_filter.mp hi).1
  have hc : (S \ A) ⊆ H := by
    intro i hi
    obtain ⟨hi, hA⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_range.mpr (by have := start i hi; omega), hA⟩
  have ht : T ⊆ H := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hs,hj⟩ := mem_inter.mp hj
    exact mem_sdiff.mpr ⟨mem_range.mpr (by have := start j hs; omega),
      fun hx => missing (mem_image₂.mpr ⟨j+d,hx,j,hj,by omega⟩)⟩
  have hdis : Disjoint (S \ A) T := good.2.mono sdiff_subset (image_subset_image inter_subset_left)
  have hT : T.card = (S ∩ A).card := card_image_of_injective _ (fun a b e => Nat.add_right_cancel e)
  have hsize := card_le_card (union_subset hc ht)
  rw [card_union_of_disjoint hdis, hT, card_sdiff_add_card_inter, show H.card = n - A.card by
    simp [H, card_sdiff_of_subset ha]] at hsize
  have hh : h < S.card := good.1
  omega

/-- Branch on which endpoint of each surviving edge is deleted. -/
private def edgeCheck (d : ℕ) : ℕ → List ℕ → Finset ℕ → Bool
  | 0, _, S => decide (∃ i ∈ S, i+d ∈ S) || decide ((sumset S).card ≤ (diffset S).card)
  | _+1, [], _ => false
  | h+1, i::is, S =>
    if i ∈ S ∧ i+d ∈ S then
      edgeCheck d h is (S.erase i) && edgeCheck d h is (S.erase (i+d))
    else edgeCheck d (h+1) is S
termination_by structural _ is _ => is

private theorem edgeCheck_sound {d : ℕ} (edges : List ℕ) (h : ℕ) (S A : Finset ℕ)
    (hs : A ⊆ S) (hc : S.card ≤ A.card + h) (missing : (d : ℤ) ∉ diffset A)
    (ok : edgeCheck d h edges S = true) : ¬ IsMSTD A := by
  have notPair {i : ℕ} (hi : i ∈ A) (hj : i+d ∈ A) : False :=
    missing (Finset.mem_image₂.mpr ⟨i+d,hj,i,hi,by omega⟩)
  induction edges generalizing h S with
  | nil =>
    cases h with
    | zero =>
      have eq : A = S := eq_of_subset_of_card_le hs (by omega)
      subst S
      simp only [edgeCheck, Bool.or_eq_true, decide_eq_true_eq] at ok
      rcases ok with ⟨i, hi, hj⟩ | h
      · exact (notPair hi hj).elim
      · exact Nat.not_lt.mpr h
    | succ h => simp [edgeCheck] at ok
  | cons i is ih =>
    cases h with
    | zero =>
      have eq : A = S := eq_of_subset_of_card_le hs (by omega)
      subst S
      simp only [edgeCheck, Bool.or_eq_true, decide_eq_true_eq] at ok
      rcases ok with ⟨j, hj, hk⟩ | h
      · exact (notPair hj hk).elim
      · exact Nat.not_lt.mpr h
    | succ h =>
      rw [edgeCheck] at ok
      split at ok
      · rename_i hit
        obtain ⟨o1,o2⟩ := Bool.and_eq_true_iff.mp ok
        by_cases hi : i ∈ A
        · exact ih h _ (subset_erase.mpr ⟨hs, notPair hi⟩)
            (by rw [card_erase_of_mem hit.2]; omega) o2
        · exact ih h _ (subset_erase.mpr ⟨hs,hi⟩)
            (by rw [card_erase_of_mem hit.1]; omega) o1
      · exact ih _ _ hs hc ok

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem short_edges (k : Fin 8) (d : Fin 18) (hp : 0 < d.val) (hd : d.val+6<k.val+16) :
    enoughPairs (k.val+16) d 6 ∨
      edgeCheck d 6 (List.range (k.val+16-d.val)) (range (k.val+16)) = true := by
  revert k d
  intro k
  fin_cases k <;> decide +kernel

private theorem small_upper {n : ℕ} (hn : 16 ≤ n) (hu : n < 24) (A : Finset ℕ)
    (ha : A ⊆ range n) (hm : IsMSTD A) : A.card ≤ n-7 := by
  by_contra! hd
  have dens : n ≤ A.card+6 := by omega
  apply fringe_upper (by omega) ha dens _ hm
  intro d hp hd'
  by_contra missing
  let k : Fin 8 := ⟨n-16,by omega⟩
  let j : Fin 18 := ⟨d,by omega⟩
  have hk : k.val+16 = n := by dsimp [k]; omega
  have ok := short_edges k j hp (by dsimp [k,j]; omega)
  change enoughPairs (k.val+16) d 6 ∨
    edgeCheck d 6 (List.range (k.val+16-d)) (range (k.val+16)) = true at ok
  rw [hk] at ok
  rcases ok with paired | checked
  · exact missing (matching_forces_difference ha dens paired)
  · exact edgeCheck_sound _ 6 _ A ha (by simpa using dens) missing checked hm

/-- The deleted positions in the construction with maximum element `m`. -/
def constructionHoles (m : ℕ) : Finset ℕ :=
  {1, 4, 5, 6, m - 3, m - 4, m - 6}

def construction (m : ℕ) : Finset ℕ := Finset.range (m + 1) \ constructionHoles m

private theorem mem_construction {x m : ℕ} :
    x ∈ construction m ↔ x ≤ m ∧ x ≠ 1 ∧ x ≠ 4 ∧ x ≠ 5 ∧ x ≠ 6 ∧
      x ≠ m - 3 ∧ x ≠ m - 4 ∧ x ≠ m - 6 := by
  simp [construction, constructionHoles]
  omega

private theorem construction_card (m : ℕ) (hm : 16 ≤ m) :
    (construction m).card = m + 1 - 7 := by
  have hsub : constructionHoles m ⊆ Finset.range (m + 1) := by
    intro x hx
    simp [constructionHoles] at hx
    simp
    omega
  have hcard : (constructionHoles m).card = 7 := by
    simp (disch := (simp; omega)) [constructionHoles, Finset.card_insert_of_notMem]
  simp [construction, Finset.card_sdiff_of_subset hsub, hcard]

private theorem construction_sums (m : ℕ) (hm : 16 ≤ m) :
    (Finset.range (2 * m + 1)).erase 1 ⊆ sumset (construction m) := by
  intro x hx
  simp only [Finset.mem_erase, Finset.mem_range] at hx
  rw [sumset, Finset.mem_image₂]
  by_cases hlow : x < 14
  · by_cases h0 : x ∈ construction m
    · exact ⟨0, mem_construction.mpr (by omega), x, h0, by omega⟩
    by_cases h2 : x - 2 ∈ construction m
    · rw [mem_construction] at h0
      exact ⟨2, mem_construction.mpr (by omega), x - 2, h2, by omega⟩
    simp only [mem_construction] at h0 h2
    exact ⟨3, mem_construction.mpr (by omega), x - 3, mem_construction.mpr (by omega), by omega⟩
  by_cases hhigh : 2 * m - 14 < x
  · by_cases h0 : x - m ∈ construction m
    · exact ⟨m, mem_construction.mpr (by omega), x - m, h0, by omega⟩
    by_cases h1 : x - (m - 1) ∈ construction m
    · exact ⟨m - 1, mem_construction.mpr (by omega), x - (m - 1), h1, by omega⟩
    by_cases h2 : x - (m - 2) ∈ construction m
    · exact ⟨m - 2, mem_construction.mpr (by omega), x - (m - 2), h2, by omega⟩
    simp only [mem_construction] at h0 h1 h2
    exact ⟨m - 5, mem_construction.mpr (by omega), x - (m - 5), mem_construction.mpr (by omega),
      by omega⟩
  exact ⟨x / 2, mem_construction.mpr (by omega), x - x / 2, mem_construction.mpr (by omega),
    by omega⟩

private theorem construction_diffs (m : ℕ) (hm : 16 ≤ m) :
    diffset (construction m) ⊆
      ((Finset.Icc (-(m : ℤ)) m).erase ((m : ℤ) - 6)).erase (6 - (m : ℤ)) := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp hx
  replace ha := mem_construction.mp ha
  replace hb := mem_construction.mp hb
  simp only [Finset.mem_erase, Finset.mem_Icc]
  omega

private theorem construction_mstd (m : ℕ) (hm : 16 ≤ m) : IsMSTD (construction m) := by
  have hs := Finset.card_le_card (construction_sums m hm)
  have hd := Finset.card_le_card (construction_diffs m hm)
  have h1 : 1 ∈ Finset.range (2 * m + 1) := by simp; omega
  have hp : (m : ℤ) - 6 ∈ Finset.Icc (-(m : ℤ)) m := by simp; omega
  have hn : 6 - (m : ℤ) ∈ (Finset.Icc (-(m : ℤ)) m).erase ((m : ℤ) - 6) := by simp; omega
  rw [Finset.card_erase_of_mem h1, Finset.card_range] at hs
  rw [Finset.card_erase_of_mem hn, Finset.card_erase_of_mem hp, Int.card_Icc] at hd
  unfold IsMSTD
  omega

set_option maxRecDepth 8192 in
/-- Every interval of length at least sixteen has a sum-dominant subset
obtained by deleting exactly seven positions. -/
theorem exists_mstd_card (n : ℕ) (hn : 16 ≤ n) :
    ∃ A ⊆ Finset.range n, IsMSTD A ∧ A.card = n - 7 := by
  by_cases h16 : n = 16
  · subst n
    exact ⟨{0, 1, 3, 7, 8, 11, 13, 14, 15}, by decide, by unfold IsMSTD; decide, by decide⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact ⟨construction m, Finset.sdiff_subset, construction_mstd m (by omega),
    construction_card m (by omega)⟩

#print axioms exists_mstd_card


/-- Every sum-dominant subset omits at least seven positions. -/
theorem mstd_card_upper {n : ℕ} (hn : 16 ≤ n) {A : Finset ℕ}
    (ha : A ⊆ range n) (h : IsMSTD A) : A.card ≤ n-7 := by
  by_cases hl : 24 ≤ n
  · exact large_upper hl A ha h
  · exact small_upper hn (by omega) A ha h

/-- The exact maximum over all sum-dominant subsets of the interval. -/
theorem maximum_mstd_card {n : ℕ} (hn : 16 ≤ n) :
    IsGreatest {k : ℕ | ∃ A ⊆ range n, IsMSTD A ∧ A.card = k} (n-7) := by
  refine ⟨exists_mstd_card n hn, ?_⟩
  rintro k ⟨A,hA,hm,rfl⟩
  exact mstd_card_upper hn hA hm

#print axioms mstd_card_upper
#print axioms maximum_mstd_card
private theorem mstd_reflected {m : ℕ} {A : Finset ℕ} (ha : A ⊆ range (m+1))
    (h : IsMSTD A) : IsMSTD (reflected m A) := by
  have hs : (sumset (reflected m A)).card = (sumset A).card := by
    unfold sumset
    rw [← reflect_pairSum ha ha, card_reflected (pairSum_bound ha ha)]
  have he : shiftedDiff m (reflected m A) = shiftedDiff m A := by
    unfold shiftedDiff
    rw [reflected_twice ha]
    ext x
    simp only [mem_image₂]
    constructor <;> rintro ⟨a,h1,b,h2,rfl⟩ <;> exact ⟨b,h2,a,h1,Nat.add_comm _ _⟩
  unfold IsMSTD at *
  rw [hs, card_shiftedDiff (reflected_sub A), he, ← card_shiftedDiff ha]
  exact h

/-- The deleted positions in the second construction with maximum element `m`. -/
def otherConstructionHoles (m : ℕ) : Finset ℕ :=
  {2, 4, 5, 6, m - 3, m - 5, m - 6}

def otherConstruction (m : ℕ) : Finset ℕ := Finset.range (m + 1) \ otherConstructionHoles m

private theorem mem_otherConstruction {x m : ℕ} :
    x ∈ otherConstruction m ↔ x ≤ m ∧ x ≠ 2 ∧ x ≠ 4 ∧ x ≠ 5 ∧ x ≠ 6 ∧
      x ≠ m - 3 ∧ x ≠ m - 5 ∧ x ≠ m - 6 := by
  simp [otherConstruction, otherConstructionHoles]
  omega

private theorem otherConstruction_card (m : ℕ) (hm : 18 ≤ m) :
    (otherConstruction m).card = m + 1 - 7 := by
  have hsub : otherConstructionHoles m ⊆ Finset.range (m + 1) := by
    intro x hx
    simp [otherConstructionHoles] at hx
    simp
    omega
  have hcard : (otherConstructionHoles m).card = 7 := by
    simp (disch := (simp; omega)) [otherConstructionHoles, Finset.card_insert_of_notMem]
  simp [otherConstruction, Finset.card_sdiff_of_subset hsub, hcard]

private theorem otherConstruction_sums (m : ℕ) (hm : 18 ≤ m) :
    (Finset.range (2 * m + 1)).erase 5 ⊆ sumset (otherConstruction m) := by
  intro x hx
  simp only [Finset.mem_erase, Finset.mem_range] at hx
  rw [sumset, Finset.mem_image₂]
  by_cases hlow : x < 14
  ·
    by_cases h0 : 0 ≤ x ∧ (x-0) ∈ otherConstruction m
    · exact ⟨0, mem_otherConstruction.mpr (by omega), (x-0), h0.2, by omega⟩
    by_cases h1 : 1 ≤ x ∧ (x-1) ∈ otherConstruction m
    · exact ⟨1, mem_otherConstruction.mpr (by omega), (x-1), h1.2, by omega⟩
    by_cases h3 : 3 ≤ x ∧ (x-3) ∈ otherConstruction m
    · exact ⟨3, mem_otherConstruction.mpr (by omega), (x-3), h3.2, by omega⟩
    by_cases h7 : 7 ≤ x ∧ (x-7) ∈ otherConstruction m
    · exact ⟨7, mem_otherConstruction.mpr (by omega), (x-7), h7.2, by omega⟩
    simp only [mem_otherConstruction] at h0 h1 h3 h7
    omega
  by_cases hhigh : 2 * m - 14 < x
  ·
    by_cases h0 : m ≤ x ∧ (x-m) ∈ otherConstruction m
    · exact ⟨m, mem_otherConstruction.mpr (by omega), (x-m), h0.2, by omega⟩
    by_cases h1 : (m-1) ≤ x ∧ (x-(m-1)) ∈ otherConstruction m
    · exact ⟨(m-1), mem_otherConstruction.mpr (by omega), (x-(m-1)), h1.2, by omega⟩
    by_cases h2 : (m-2) ≤ x ∧ (x-(m-2)) ∈ otherConstruction m
    · exact ⟨(m-2), mem_otherConstruction.mpr (by omega), (x-(m-2)), h2.2, by omega⟩
    by_cases h4 : (m-4) ≤ x ∧ (x-(m-4)) ∈ otherConstruction m
    · exact ⟨(m-4), mem_otherConstruction.mpr (by omega), (x-(m-4)), h4.2, by omega⟩
    by_cases h7 : (m-7) ≤ x ∧ (x-(m-7)) ∈ otherConstruction m
    · exact ⟨(m-7), mem_otherConstruction.mpr (by omega), (x-(m-7)), h7.2, by omega⟩
    simp only [mem_otherConstruction] at h0 h1 h2 h4 h7
    omega
  exact ⟨x / 2, mem_otherConstruction.mpr (by omega), x - x / 2, mem_otherConstruction.mpr (by omega),
    by omega⟩

private theorem otherConstruction_diffs (m : ℕ) (hm : 18 ≤ m) :
    diffset (otherConstruction m) ⊆
      ((Finset.Icc (-(m : ℤ)) m).erase ((m : ℤ) - 6)).erase (6 - (m : ℤ)) := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp hx
  replace ha := mem_otherConstruction.mp ha
  replace hb := mem_otherConstruction.mp hb
  simp only [Finset.mem_erase, Finset.mem_Icc]
  omega

private theorem otherConstruction_mstd (m : ℕ) (hm : 18 ≤ m) : IsMSTD (otherConstruction m) := by
  have hs := Finset.card_le_card (otherConstruction_sums m hm)
  have hd := Finset.card_le_card (otherConstruction_diffs m hm)
  have h1 : 5 ∈ Finset.range (2 * m + 1) := by simp; omega
  have hp : (m : ℤ) - 6 ∈ Finset.Icc (-(m : ℤ)) m := by simp; omega
  have hn : 6 - (m : ℤ) ∈ (Finset.Icc (-(m : ℤ)) m).erase ((m : ℤ) - 6) := by simp; omega
  rw [Finset.card_erase_of_mem h1, Finset.card_range] at hs
  rw [Finset.card_erase_of_mem hn, Finset.card_erase_of_mem hp, Int.card_Icc] at hd
  unfold IsMSTD
  omega


private theorem pad_seven_bits {a : ℕ} {L : Finset ℕ} (hl : ∀ i, a.testBit i = true ↔ i ∈ L) :
    ∀ i < 14, (a ||| 16256).testBit i = true ↔ i ∈ padTo 7 L := by
  intro i hi
  have h : (16256 : ℕ).testBit i = true ↔ 7 ≤ i ∧ i ≤ 13 :=
    (by decide : ∀ j : Fin 14, (16256 : ℕ).testBit j.val = true ↔ 7 ≤ j.val ∧ j.val ≤ 13) ⟨i,hi⟩
  simp [padTo, Nat.testBit_or, hl, h]

/-- The four ordered pairs of occupied outer fringes. -/
private def fourFringes (L R : Finset ℕ) : Prop :=
  (L = {0,1,3} ∧ R = {0,1,2,4}) ∨ (L = {0,1,2,4} ∧ R = {0,1,3}) ∨
  (L = {0,2,3} ∧ R = {0,1,2,5}) ∨ (L = {0,1,2,5} ∧ R = {0,2,3})

/-- A four-bit unsigned quantity at every one of the 128 right fringe masks. -/
private structure VPlanes where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat

private def vValue (s : VPlanes) (y : Nat) :=
  (s.b0.testBit y).toNat + 2*(s.b1.testBit y).toNat +
  4*(s.b2.testBit y).toNat + 8*(s.b3.testBit y).toNat

private def vFull : Nat := 2^128-1
private theorem vFull_bit {y : Nat} (hy : y < 128) : vFull.testBit y = true := by
  unfold vFull
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hy

/-- Bit y of input plane i records whether the right fringe y contains i. -/
private def vInput : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000
  | _ => 0

/-- These two tables store right-fringe population and padded self-sum count,
with the low bit first. Their values are verified for every mask in `vTables`. -/
private def vPop : VPlanes :=
  ⟨0x96696996699696696996966996696996,
   0xe88181178117177e8117177e177e7ee8,
   0xfffefee8fee8e880fee8e880e8808000,
   0x0⟩

private def vSelf : VPlanes :=
  ⟨0x241a2344262d38ba241c267327626d44,
   0x9c879fc29ea287799c839bf19fe0c23c,
   0xeae9e9a9e8c9e990eae9e998e989a994,
   0xfffefefefffefeeefffefeeefefefeea⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem vInput_bit (i : Fin 7) (y : Fin 128) :
    (vInput i).testBit y = y.val.testBit i := by revert i y; decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem vTables (y : Fin 128) :
    vValue vPop y = lowCount 7 y ∧
    vValue vSelf y = lowCount 14 (convol (y.val ||| 16256) 14 (y.val ||| 16256)) := by
  revert y
  decide +kernel

/-- Transpose one column of the binary sumset convolution. -/
private def vHit (x t : Nat) : Nat → Nat
  | 0 => 0
  | w+1 => vHit x t w ||| (if x.testBit w && decide (w ≤ t) then vInput (t-w) else 0)

private theorem vHit_bit (x t w : Nat) (ht : t < 7) (y : Fin 128) :
    (vHit x t w).testBit y = (convol y w x).testBit t := by
  induction w with
  | zero => simp [vHit,convol]
  | succ w ih =>
    simp only [vHit,convol,Nat.testBit_or,ih]
    by_cases hw : w ≤ t
    · have hs := vInput_bit ⟨t-w,by omega⟩ y
      cases x.testBit w <;> simp [hw,Nat.testBit_shiftLeft,hs]
    · cases x.testBit w <;> simp [hw,Nat.testBit_shiftLeft]

/-- Add one cross-sum hit in each column, propagating the carry through three bits. -/
private def vPush (s : VPlanes) (p : Nat) : VPlanes :=
  ⟨s.b0 ^^^ p, s.b1 ^^^ (s.b0 &&& p), s.b2 ^^^ (s.b1 &&& s.b0 &&& p), 0⟩

private theorem vPush_bit {s : VPlanes} {p y : Nat} (hz : s.b3 = 0) (h : vValue s y < 7) :
    vValue (vPush s p) y = vValue s y + (p.testBit y).toNat := by
  simp only [vValue,vPush,Nat.testBit_xor,Nat.testBit_and,hz,Nat.zero_testBit,
    Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at *
  cases a : s.b0.testBit y <;> cases b : s.b1.testBit y <;> cases c : s.b2.testBit y <;>
    cases d : p.testBit y <;> simp_all [Bool.toNat]

private def vCounter (x : Nat) : Nat → VPlanes
  | 0 => ⟨0,0,0,0⟩
  | w+1 => vPush (vCounter x w) (vHit x w 7)

private theorem vCounter_high (x w : Nat) : (vCounter x w).b3 = 0 := by cases w <;> rfl

private theorem vCount_le (w m : Nat) : lowCount w m ≤ w := by
  induction w with
  | zero => exact Nat.zero_le 0
  | succ w ih =>
    have hb : (m.testBit w).toNat ≤ 1 := by cases m.testBit w <;> decide
    exact Nat.add_le_add ih hb

private theorem vCounter_bit (x w : Nat) (hw : w ≤ 7) (y : Fin 128) :
    vValue (vCounter x w) y = lowCount w (convol y 7 x) := by
  induction w with
  | zero => simp [vValue,vCounter,lowCount]
  | succ w ih =>
    have e := ih (by omega)
    have le := vCount_le w (convol y 7 x)
    rw [vCounter,vPush_bit (vCounter_high ..) (by omega),e,vHit_bit x w 7 (by omega) y,lowCount]

/-- Compare four unsigned bit planes simultaneously with a scalar threshold. -/
private def vStep (k i plane lower : Nat) :=
  if k.testBit i then plane &&& lower else plane ||| lower

private def vGE (s : VPlanes) (k : Nat) :=
  if 16 ≤ k then 0 else
    vStep k 3 s.b3 (vStep k 2 s.b2 (vStep k 1 s.b1 (vStep k 0 s.b0 vFull)))

private def vStepB (k i : Nat) (plane lower : Bool) :=
  if k.testBit i then plane && lower else plane || lower

private theorem vStep_bit (k i plane lower y : Nat) :
    (vStep k i plane lower).testBit y = vStepB k i (plane.testBit y) (lower.testBit y) := by
  cases h : k.testBit i <;> simp [vStep,vStepB,h]

private theorem vGE_bit (s : VPlanes) (k : Nat) (y : Fin 128) :
    (vGE s k).testBit y = decide (k ≤ vValue s y) := by
  by_cases h : 16 ≤ k
  · have maxV : vValue s y < 16 := by
      unfold vValue
      cases s.b0.testBit y <;> cases s.b1.testBit y <;> cases s.b2.testBit y <;>
        cases s.b3.testBit y <;> decide
    simp [vGE,h,show ¬ k ≤ vValue s y by omega]
  · have rule : ∀ j : Fin 16, ∀ a b c d : Bool,
        (vStepB j 3 d (vStepB j 2 c (vStepB j 1 b (vStepB j 0 a true))) = true) ↔
        j.val ≤ a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat := by decide +kernel
    apply Bool.eq_iff_iff.mpr
    simp only [vGE,ite_eq_right h,vStep_bit,vFull_bit y.isLt]
    have cmp := rule ⟨k,by omega⟩ (s.b0.testBit y) (s.b1.testBit y) (s.b2.testBit y) (s.b3.testBit y)
    constructor
    · intro hb
      apply decide_eq_true
      exact cmp.mp hb
    · intro hb
      apply cmp.mpr
      exact of_decide_eq_true hb

private def vUnion (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => vUnion f k ||| f k

private theorem vUnion_of_hit {f : Nat → Nat} {y i w : Nat} (hi : i < w)
    (h : (f i).testBit y = true) : (vUnion f w).testBit y = true := by
  induction w with
  | zero => omega
  | succ w ih =>
    rw [vUnion,Nat.testBit_or,Bool.or_eq_true]
    by_cases he : i = w
    · exact Or.inr (he ▸ h)
    · exact Or.inl (ih (by omega))

/-- The row consists of right masks meeting the occupancy and strict score bounds.
The union considers each possible cross-sum count from zero through seven. -/
private def vRow (x : Nat) :=
  let count := vCounter x 7
  let sx := vValue vSelf x
  vGE vPop (7-vValue vPop x) &&& vUnion (fun k =>
    (vFull ^^^ vGE count (k+1)) &&& vGE vSelf (15+2*k-sx)) 8

private def vWinners (x : Nat) :=
  if x = 11 then 2^23 else if x = 23 then 2^11 else
  if x = 13 then 2^39 else if x = 39 then 2^13 else 0

private theorem vRow_complete (x y : Fin 128) (hp : 7 ≤ lowCount 7 x + lowCount 7 y)
    (hs : 2*lowCount 7 (convol y 7 x)+14 <
      lowCount 14 (convol (x.val ||| 16256) 14 (x.val ||| 16256)) +
      lowCount 14 (convol (y.val ||| 16256) 14 (y.val ||| 16256))) :
    (vRow x).testBit y = true := by
  obtain ⟨px,sx⟩ := vTables x
  obtain ⟨py,sy⟩ := vTables y
  let k := lowCount 7 (convol y 7 x)
  have hk : k ≤ 7 := vCount_le .. 
  have ec : vValue (vCounter x 7) y = k := vCounter_bit x 7 (by decide) y
  unfold vRow
  rw [Nat.testBit_and,Bool.and_eq_true,vGE_bit,decide_eq_true_eq]
  refine ⟨by omega, vUnion_of_hit (i := k) (by omega) ?_⟩
  rw [Nat.testBit_and,Nat.testBit_xor,vFull_bit y.isLt,vGE_bit,vGE_bit,ec]
  have hnot : ¬ k+1 ≤ k := by omega
  have hsum : 15+2*k-vValue vSelf x ≤ vValue vSelf y := by dsimp [k]; omega
  simp [hnot,hsum]

private theorem vWinners_sound {x y : Nat} (h : (vWinners x).testBit y = true) :
    (x = 11 ∧ y = 23) ∨ (x = 23 ∧ y = 11) ∨ (x = 13 ∧ y = 39) ∨ (x = 39 ∧ y = 13) := by
  have single {r : Nat} (hr : ((2 : Nat)^r).testBit y = true) : y = r := by
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hr
    exact hr.symm
  unfold vWinners at h
  split at h
  · exact Or.inl ⟨‹x = 11›,single (r := 23) h⟩
  split at h
  · exact Or.inr (Or.inl ⟨‹x = 23›,single (r := 11) h⟩)
  split at h
  · exact Or.inr (Or.inr (Or.inl ⟨‹x = 13›,single (r := 39) h⟩))
  split at h
  · exact Or.inr (Or.inr (Or.inr ⟨‹x = 39›,single (r := 13) h⟩))
  · simp at h

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem vRows : ∀ x : Fin 128, vRow x = vWinners x := by decide +kernel

private theorem vertical_certificate (x y : Fin 128) (hp : 7 ≤ lowCount 7 x + lowCount 7 y)
    (hs : 2*lowCount 7 (convol y 7 x)+14 <
      lowCount 14 (convol (x.val ||| 16256) 14 (x.val ||| 16256)) +
      lowCount 14 (convol (y.val ||| 16256) 14 (y.val ||| 16256))) :
    (x.val = 11 ∧ y.val = 23) ∨ (x.val = 23 ∧ y.val = 11) ∨
    (x.val = 13 ∧ y.val = 39) ∨ (x.val = 39 ∧ y.val = 13) := by
  apply vWinners_sound
  rw [← vRows x]
  exact vRow_complete x y hp hs


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem seven_patterns {L R : Finset ℕ} (hl : L ⊆ range 7) (hr : R ⊆ range 7)
    (hc : 7 ≤ L.card + R.card)
    (hs : 2 * (fringe 7 L R).card + 14 <
      (fringe 14 (padTo 7 L) (padTo 7 L)).card + (fringe 14 (padTo 7 R) (padTo 7 R)).card) :
    fourFringes L R := by
  obtain ⟨a,ha,al⟩ := encodeMask hl
  obtain ⟨b,hb,br⟩ := encodeMask hr
  have eq {S : Finset ℕ} {m : ℕ} (hS : S ⊆ range 7) (h : ∀ i, m.testBit i = true ↔ i ∈ S) :
      S = readMask 7 m := by
    ext i
    simp only [readMask,mem_filter,mem_range,h]
    exact (and_iff_right_of_imp fun hi => mem_range.mp (hS hi)).symm
  have eL := eq hl al
  have eR := eq hr br
  rw [fringe_count (pad_seven_bits al) (pad_seven_bits al), fringe_count (pad_seven_bits br) (pad_seven_bits br),
      fringe_count (fun i _ => al i) (fun i _ => br i)] at hs
  rw [eL,eR,← lowCount_eq,← lowCount_eq] at hc
  have h := vertical_certificate
  rw [eL,eR]
  rcases h ⟨a,ha⟩ ⟨b,hb⟩ hc hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    unfold fourFringes <;> decide

/-- Given the occupied positions at each end, fill every position between the fringes. -/
def withFringes (m : ℕ) (L R : Finset ℕ) : Finset ℕ :=
  (L ∪ Icc 7 (m-7)) ∪ R.image (m - ·)

/-- The four extremal interval patterns, indexed by their largest element. -/
def extremalPatterns (m : ℕ) : Finset (Finset ℕ) :=
  {withFringes m {0,1,3} {0,1,2,4}, withFringes m {0,1,2,4} {0,1,3},
   withFringes m {0,2,3} {0,1,2,5}, withFringes m {0,1,2,5} {0,2,3}}

private theorem fill_fringes {m : ℕ} (hm : 18 ≤ m) {A : Finset ℕ} (ha : A ⊆ range (m+1))
    (hc : m+1 ≤ A.card+7) (h : fourFringes (low 7 A) (low 7 (reflected m A))) :
    A ∈ extremalPatterns m := by
  let L := low 7 A
  let R := low 7 (reflected m A)
  have hs : L.card+R.card = 7 := by
    change fourFringes L R at h
    rcases h with ⟨hL,hR⟩ | ⟨hL,hR⟩ | ⟨hL,hR⟩ | ⟨hL,hR⟩ <;> rw [hL,hR] <;> decide
  have split := split_card (by omega : 2*7 ≤ m+1) ha
  change A.card = L.card + (A ∩ Icc 7 (m-7)).card + R.card at split
  have hmid : Icc 7 (m-7) ⊆ A := by
    have hfull : Icc 7 (m-7) = A ∩ Icc 7 (m-7) := by
      symm
      apply eq_of_subset_of_card_le inter_subset_right
      rw [Nat.card_Icc]
      omega
    exact hfull.le.trans inter_subset_left
  have e : A = withFringes m L R := by
    ext x
    constructor
    · intro hx
      have hxm := mem_range.mp (ha hx)
      by_cases hl : x < 7
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hl,hx⟩))
      by_cases hr : x ≤ m-7
      · exact mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨by omega,hr⟩))
      refine mem_union_right _ (mem_image.mpr ⟨m-x,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩)
      exact mem_image_of_mem _ hx
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact (mem_filter.mp hx).2
        · exact hmid hx
      · obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
        have hh := (mem_filter.mp ha').2
        exact (mem_reflected ha (by have := mem_range.mp (reflected_sub _ hh); omega)).mp hh
  change fourFringes L R at h
  rw [e]
  rcases h with ⟨hL,hR⟩ | ⟨hL,hR⟩ | ⟨hL,hR⟩ | ⟨hL,hR⟩ <;> rw [hL,hR] <;> simp [extremalPatterns]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem seven_short_edges (k : Fin 9) (d : Fin 21) (hp : 0 < d.val) (hd : d.val+7<k.val+19) :
    enoughPairs (k.val+19) d 7 ∨ edgeCheck d 7 (List.range (k.val+19-d.val)) (range (k.val+19)) = true := by
  revert d
  fin_cases k <;> decide +kernel

/-- An extremal set of length at least nineteen has one of four fringe patterns. -/
theorem extremizer_mem_patterns {n : ℕ} (hn : 19 ≤ n) (A : Finset ℕ)
    (ha : A ⊆ range n) (hc : A.card = n-7) (h : IsMSTD A) : A ∈ extremalPatterns (n-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 18 ≤ m := by omega
  have hd : m+1 ≤ A.card+7 := by omega
  have cen : Icc 7 (2*m-7) ⊆ shiftedDiff m A := by
    by_cases hbig : 28 ≤ m+1
    · exact central_differences ha hd (by omega)
    apply central_of_positive (by omega) ha hd
    intro d hp hdm
    by_contra hmiss
    let k : Fin 9 := ⟨m+1-19,by omega⟩
    let t : Fin 21 := ⟨d,by omega⟩
    have e : k.val+19 = m+1 := by dsimp [k]; omega
    have hh := seven_short_edges k t hp (by simpa only [e] using hdm)
    change enoughPairs (k.val+19) d 7 ∨ edgeCheck d 7 (List.range (k.val+19-d)) (range (k.val+19)) = true at hh
    rw [e] at hh
    rcases hh with paired | checked
    · exact hmiss (matching_forces_difference ha hd paired)
    · exact edgeCheck_sound _ _ _ _ ha (by simpa using hd) hmiss checked h
  apply fill_fringes hm ha hd
  apply seven_patterns (filter_subset _ _) (filter_subset _ _) (occupancy ha hd (by omega))
  exact padded_dominance (by omega) ha cen h

private theorem reflect_fringes {m : ℕ} (hm : 18 ≤ m) (L R : Finset ℕ)
    (hL : L ⊆ range 7) (hR : R ⊆ range 7) :
    reflected m (withFringes m L R) = withFringes m R L := by
  have lb : L ⊆ range (m+1) := by intro i hi; exact mem_range.mpr (by have := mem_range.mp (hL hi); omega)
  have rb : R ⊆ range (m+1) := by intro i hi; exact mem_range.mpr (by have := mem_range.mp (hR hi); omega)
  have hc : Icc 7 (m-7) ⊆ range (m+1) := by
    intro i hi
    exact mem_range.mpr (by have := (mem_Icc.mp hi).2; omega)
  have hfull : withFringes m L R ⊆ range (m+1) := union_subset (union_subset lb hc) (reflected_sub _)
  have hrev : withFringes m R L ⊆ range (m+1) := union_subset (union_subset rb hc) (reflected_sub _)
  ext x
  by_cases hx : x ≤ m
  · rw [mem_reflected hfull hx]
    change ((m-x ∈ L ∪ Icc 7 (m-7) ∪ reflected m R) ↔ x ∈ R ∪ Icc 7 (m-7) ∪ reflected m L)
    simp only [mem_union, mem_Icc, mem_reflected rb (Nat.sub_le _ _), Nat.sub_sub_self hx, mem_reflected lb hx]
    have h : 7 ≤ m-x ∧ m-x ≤ m-7 ↔ 7 ≤ x ∧ x ≤ m-7 := by omega
    rw [h]
    simp only [or_comm, or_left_comm]
  · exact iff_of_false (fun h => hx (by have := mem_range.mp (reflected_sub _ h); omega))
      (fun h => hx (by have := mem_range.mp (hrev h); omega))

private theorem first_pattern {m : ℕ} (hm : 18 ≤ m) :
    withFringes m {0,2,3} {0,1,2,5} = construction m := by
  ext x
  rw [mem_construction]
  simp [withFringes]
  omega

private theorem second_pattern {m : ℕ} (hm : 18 ≤ m) :
    withFringes m {0,1,3} {0,1,2,4} = otherConstruction m := by
  ext x
  rw [mem_otherConstruction]
  simp [withFringes]
  omega

private theorem reflected_witness {m : ℕ} {A : Finset ℕ} (ha : A ⊆ range (m+1))
    (hh : IsMSTD A ∧ A.card = m+1-7) :
    IsMSTD (reflected m A) ∧ (reflected m A).card = m+1-7 :=
  ⟨mstd_reflected ha hh.1, (card_reflected ha).trans hh.2⟩

theorem pattern_is_extremal {m : ℕ} (hm : 18 ≤ m) {A : Finset ℕ} (ha : A ∈ extremalPatterns m) :
    IsMSTD A ∧ A.card = m+1-7 := by
  let P (S : Finset ℕ) := IsMSTD S ∧ S.card = m+1-7
  have h₁ : P (construction m) := ⟨construction_mstd m (by omega), construction_card m (by omega)⟩
  have h₂ : P (otherConstruction m) := ⟨otherConstruction_mstd m hm, otherConstruction_card m hm⟩
  have r₁ := reflect_fringes hm {0,2,3} {0,1,2,5} (by decide) (by decide)
  have r₂ := reflect_fringes hm {0,1,3} {0,1,2,4} (by decide) (by decide)
  simp only [extremalPatterns, mem_insert, mem_singleton] at ha
  rcases ha with h | h | h | h
  · exact (congrArg P (h.trans (second_pattern hm))).mpr h₂
  · have e := (h.trans r₂.symm).trans (congrArg (reflected m) (second_pattern hm))
    exact (congrArg P e).mpr (reflected_witness (A := otherConstruction m) sdiff_subset h₂)
  · exact (congrArg P (h.trans (first_pattern hm))).mpr h₁
  · have e := (h.trans r₁.symm).trans (congrArg (reflected m) (first_pattern hm))
    exact (congrArg P e).mpr (reflected_witness (A := construction m) sdiff_subset h₁)

private theorem low_withFringes {m : ℕ} (hm : 18 ≤ m) {L R : Finset ℕ}
    (hl : L ⊆ range 7) (hr : R ⊆ range 7) :
    low 7 (withFringes m L R) = L := by
  ext i
  constructor
  · intro h
    obtain ⟨hi, hh⟩ := mem_filter.mp h
    have ht := mem_range.mp hi
    rcases mem_union.mp hh with h | h
    · rcases mem_union.mp h with h | h
      · exact h
      · have := (mem_Icc.mp h).1
        omega
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      have := mem_range.mp (hr hj)
      omega
  · intro h
    exact mem_filter.mpr ⟨hl h, mem_union_left _ (mem_union_left _ h)⟩

/-- The four listed patterns are pairwise distinct for every length in the classification. -/
theorem extremalPatterns_card {m : ℕ} (hm : 18 ≤ m) : (extremalPatterns m).card = 4 := by
  let L : Finset ℕ := {0,1,3}
  let R : Finset ℕ := {0,1,2,4}
  let U : Finset ℕ := {0,2,3}
  let V : Finset ℕ := {0,1,2,5}
  have Lh : low 7 (withFringes m L R) = L := low_withFringes hm (by dsimp [L]; decide) (by dsimp [R]; decide)
  have Rh : low 7 (withFringes m R L) = R := low_withFringes hm (by dsimp [R]; decide) (by dsimp [L]; decide)
  have Uh : low 7 (withFringes m U V) = U := low_withFringes hm (by dsimp [U]; decide) (by dsimp [V]; decide)
  have Vh : low 7 (withFringes m V U) = V := low_withFringes hm (by dsimp [V]; decide) (by dsimp [U]; decide)
  have h : (extremalPatterns m).image (low 7) = {L,R,U,V} := by
    change (({withFringes m L R, withFringes m R L, withFringes m U V,
      withFringes m V U} : Finset (Finset ℕ)).image (low 7)) = _
    simp only [image_insert, image_singleton, Lh, Rh, Uh, Vh]
  have le := card_image_le (s := extremalPatterns m) (f := low 7)
  rw [h] at le
  have s : ({L,R,U,V} : Finset (Finset ℕ)).card = 4 := by dsimp [L,R,U,V]; decide
  have top : (extremalPatterns m).card ≤ 4 := by
    unfold extremalPatterns
    calc
      _ ≤ _ := card_insert_le ..
      _ ≤ _ := Nat.add_le_add_right (card_insert_le ..) _
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le ..) _) _
      _ = 4 := by simp
  omega



/-- Exactly these four sets attain the maximum size in every interval of length
at least nineteen. The pairs of occupied fringes are listed in `extremalPatterns`. -/
theorem extremizers_classification (n : ℕ) (hn : 19 ≤ n) :
    (extremalPatterns (n-1)).card = 4 ∧
      ∀ A : Finset ℕ, A ∈ extremalPatterns (n-1) ↔ A ⊆ range n ∧ IsMSTD A ∧ A.card = n-7 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 18 ≤ m := by omega
  refine ⟨extremalPatterns_card hm, fun A => ⟨?_,?_⟩⟩
  · intro h
    have bound {L R : Finset ℕ} (hL : L ⊆ range 7) : withFringes m L R ⊆ range (m+1) := by
      refine union_subset (union_subset ?_ ?_) (reflected_sub _)
      · intro i hi
        exact mem_range.mpr (by have := mem_range.mp (hL hi); omega)
      · intro i hi
        exact mem_range.mpr (by have := (mem_Icc.mp hi).2; omega)
    refine ⟨?_,pattern_is_extremal hm h⟩
    change A ∈ extremalPatterns m at h
    simp only [extremalPatterns, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact bound (by decide)
  · rintro ⟨ha,hA,hc⟩
    exact extremizer_mem_patterns hn A ha hc hA

#print axioms extremizer_mem_patterns
#print axioms pattern_is_extremal
#print axioms extremalPatterns_card
#print axioms extremizers_classification

end Chu2020MSTD
