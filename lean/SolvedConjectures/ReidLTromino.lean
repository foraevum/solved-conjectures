module

meta import Lean.Elab.Command
meta import Lean.Meta.AppBuilder
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Powerset

public section

/-! # Evenness of rectangular L-tromino tiling counts

Reflect the first full-height slab whose right edge cuts no tile. The absence
of an interior cut in this slab prevents the reflected tiling from being fixed.
-/

namespace ReidLTromino

/-- The bounding box starts at (x,y). One row contains two cells, the other one. -/
structure Tile where
  x : ℕ
  y : ℕ
  fullUpper : Bool
  singleRight : Bool
  deriving DecidableEq

def Tile.covers (t : Tile) (x y : ℕ) : Prop :=
  (y = t.y + t.fullUpper.toNat ∧ (x = t.x ∨ x = t.x + 1)) ∨
  (y = t.y + (!t.fullUpper).toNat ∧ x = t.x + t.singleRight.toNat)

/-- A tiling is an unordered finite set of legal placements that partition the board. -/
structure Valid (w h : ℕ) (s : Finset Tile) : Prop where
  fits : ∀ t ∈ s, t.x + 1 < w ∧ t.y + 1 < h
  covers : ∀ x < w, ∀ y < h, ∃ t ∈ s, t.covers x y
  unique : ∀ t ∈ s, ∀ u ∈ s, ∀ x y, t.covers x y → u.covers x y → t = u

abbrev Tiling (w h : ℕ) := {s : Finset Tile // Valid w h s}

private def placements (w h : ℕ) : Finset Tile :=
  (((Finset.range w ×ˢ Finset.range h) ×ˢ (Finset.univ : Finset (Bool × Bool))).image
    fun ((x,y),(a,b)) => ⟨x,y,a,b⟩)

private instance (w h : ℕ) : Finite (Tiling w h) := by
  classical
  let pack (a : Tiling w h) : ↥(placements w h).powerset := ⟨a.val, by
    apply Finset.mem_powerset.mpr
    intro t ht
    obtain ⟨hx,hy⟩ := a.property.fits t ht
    apply Finset.mem_image.mpr
    exact ⟨((t.x,t.y),(t.fullUpper,t.singleRight)), by simp; omega, rfl⟩⟩
  exact Finite.of_injective pack fun _ _ e => Subtype.ext (congrArg (fun z : ↥(placements w h).powerset => z.val) e)

private noncomputable instance (w h : ℕ) : Fintype (Tiling w h) := Fintype.ofFinite _

/-- Number of tilings of the labeled rectangle; rotations of the board are not identified. -/
noncomputable def rectangleCount (w h : ℕ) : ℕ := Fintype.card (Tiling w h)

private def cut (s : Finset Tile) (k : ℕ) : Prop := 0 < k ∧ ∀ t ∈ s, t.x + 1 ≠ k

private theorem rightCut (a : Tiling w h) (hw : 0 < w) : cut a.val w :=
  ⟨hw, fun t ht => Nat.ne_of_lt (a.property.fits t ht).1⟩

private noncomputable def firstCut (a : Tiling w h) (hw : 0 < w) : ℕ := by
  classical
  exact Nat.find (show ∃ k, cut a.val k from ⟨w, rightCut a hw⟩)

private theorem firstCut_spec (a : Tiling w h) (hw : 0 < w) : cut a.val (firstCut a hw) := by
  classical
  exact Nat.find_spec (show ∃ k, cut a.val k from ⟨w, rightCut a hw⟩)

private theorem firstCut_le (a : Tiling w h) (hw : 0 < w) (hc : cut a.val i) :
    firstCut a hw ≤ i := by
  classical
  exact Nat.find_min' (show ∃ k, cut a.val k from ⟨w, rightCut a hw⟩) hc

private theorem crossed (a : Tiling w h) (hw : 0 < w) (hi : 0 < i) (hik : i < firstCut a hw) :
    ∃ t ∈ a.val, t.x + 1 = i := by
  by_contra! hn
  exact (Nat.not_le_of_gt hik) (firstCut_le a hw ⟨hi, hn⟩)

/-- Reflection acts on the first k columns only. -/
private def reflectX (k x : ℕ) : ℕ := if x < k then k - (x + 1) else x

private def reflectTile (k : ℕ) (t : Tile) : Tile :=
  if t.x + 1 < k then ⟨k - (t.x + 2), t.y, t.fullUpper, !t.singleRight⟩ else t

private theorem reflectX_twice (k x : ℕ) : reflectX k (reflectX k x) = x := by
  unfold reflectX
  split_ifs <;> omega

private theorem reflectX_lt (hx : x < w) (hk : k ≤ w) : reflectX k x < w := by
  unfold reflectX
  split_ifs <;> omega

private theorem reflectTile_twice (k : ℕ) (t : Tile) : reflectTile k (reflectTile k t) = t := by
  rcases t with ⟨a,b,c,d⟩
  by_cases ha : a + 1 < k
  · have ha' : k - (a + 2) + 1 < k := by omega
    have e : k - (k - (a + 2) + 2) = a := by omega
    simp [reflectTile, ha, ha', e]
  · simp [reflectTile, ha]

private theorem covering_reflect (t : Tile) (k x y : ℕ) (hgap : t.x + 1 ≠ k) :
    (reflectTile k t).covers (reflectX k x) y ↔ t.covers x y := by
  rcases t with ⟨a,b,c,d⟩
  change a + 1 ≠ k at hgap
  cases c <;> cases d <;> unfold reflectTile reflectX Tile.covers <;>
    split_ifs <;> simp_all <;> omega

private theorem cover_columns (t : Tile) (hc : t.covers x y) : t.x ≤ x ∧ x ≤ t.x + 1 := by
  cases t with
  | mk a b c d =>
    cases d <;> simp_all [Tile.covers] <;> omega

private def mirror (a : Tiling w h) (k : ℕ) (hk : k ≤ w) (hc : cut a.val k) : Tiling w h :=
  ⟨a.val.image (reflectTile k), by
    constructor
    · intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hx,hy⟩ := a.property.fits t ht
      unfold reflectTile
      split_ifs <;> (try dsimp) <;> omega
    · intro x hx y hy
      obtain ⟨t, ht, cover⟩ := a.property.covers _ (reflectX_lt hx hk) y hy
      refine ⟨reflectTile k t, Finset.mem_image_of_mem _ ht, ?_⟩
      simpa only [reflectX_twice] using
        (covering_reflect t k (reflectX k x) y (hc.2 t ht)).mpr cover
    · intro t ht u hu x y h₁ h₂
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      apply congrArg (reflectTile k)
      apply a.property.unique p hp q hq (reflectX k x) y
      · apply (covering_reflect p k (reflectX k x) y (hc.2 p hp)).mp
        simpa only [reflectX_twice] using h₁
      · apply (covering_reflect q k (reflectX k x) y (hc.2 q hq)).mp
        simpa only [reflectX_twice] using h₂⟩

private noncomputable def flip (hw : 0 < w) (a : Tiling w h) : Tiling w h :=
  mirror a (firstCut a hw) (firstCut_le a hw (rightCut a hw)) (firstCut_spec a hw)

private theorem mem_flip (a : Tiling w h) (hw : 0 < w) (t : Tile) :
    t ∈ (flip hw a).val ↔ ∃ u ∈ a.val, reflectTile (firstCut a hw) u = t :=
  Finset.mem_image

private theorem flip_firstCut (a : Tiling w h) (hw : 0 < w) :
    firstCut (flip hw a) hw = firstCut a hw := by
  let k := firstCut a hw
  let i := firstCut (flip hw a) hw
  have hk : cut a.val k := firstCut_spec a hw
  have hi : cut (flip hw a).val i := firstCut_spec _ hw
  change i = k
  apply Nat.le_antisymm
  · apply firstCut_le
    refine ⟨hk.1, ?_⟩
    intro t ht
    obtain ⟨u,hu,rfl⟩ := (mem_flip a hw t).mp ht
    have hn := hk.2 u hu
    change (reflectTile k u).x + 1 ≠ k
    unfold reflectTile
    split_ifs <;> dsimp <;> omega
  · by_contra! his
    have ip := hi.1
    obtain ⟨t, ht, he⟩ := crossed a hw (i := k-i) (by omega) (by change k-i < k; omega)
    have ht' : reflectTile k t ∈ (flip hw a).val := (mem_flip a hw _).mpr ⟨t,ht,rfl⟩
    have exclusion := hi.2 _ ht'
    have inside : t.x + 1 < k := by omega
    simp only [reflectTile, ite_eq_left inside] at exclusion
    omega

private theorem flip_involutive (hw : 0 < w) : Function.Involutive (flip (h := h) hw) := by
  intro a
  apply Subtype.ext
  ext t
  rw [mem_flip, flip_firstCut]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨v,hv,rfl⟩ := (mem_flip a hw u).mp hu
    simpa only [reflectTile_twice] using hv
  · intro ht
    exact ⟨_, (mem_flip a hw _).mpr ⟨t,ht,rfl⟩, reflectTile_twice _ _⟩

private theorem reflect_ne (t : Tile) (hin : t.x + 1 < k) : reflectTile k t ≠ t := by
  intro e
  have bad := congrArg Tile.singleRight e
  simp only [reflectTile, ite_eq_left hin] at bad
  cases t.singleRight <;> simp_all

private theorem flip_no_fixed (hw : 0 < w) (hh : 0 < h) (a : Tiling w h) : flip hw a ≠ a := by
  intro fix
  let k := firstCut a hw
  have hk : cut a.val k := firstCut_spec a hw
  have kp := hk.1
  have kw : k ≤ w := firstCut_le a hw (rightCut a hw)
  have closed (t : Tile) (ht : t ∈ a.val) : reflectTile k t ∈ a.val := by
    rw [← fix]
    exact (mem_flip a hw _).mpr ⟨t,ht,rfl⟩
  by_cases odd : k % 2 = 1
  · obtain ⟨t,ht,hcover⟩ := a.property.covers (k/2) (by omega) 0 hh
    have col := cover_columns t hcover
    have forb := hk.2 t ht
    have inside : t.x + 1 < k := by omega
    have center : reflectX k (k/2) = k/2 := by simp [reflectX, show k/2 < k by omega]; omega
    have hreflect := (covering_reflect t k (k/2) 0 forb).mpr hcover
    rw [center] at hreflect
    exact reflect_ne t inside (a.property.unique _ (closed t ht) t ht _ _ hreflect hcover)
  · obtain ⟨t,ht,he⟩ := crossed a hw (i := k/2) (by omega) (by change k/2 < k; omega)
    have inside : t.x + 1 < k := by omega
    have sameX : k - (t.x + 2) = t.x := by omega
    have orig : t.covers t.x (t.y + t.fullUpper.toNat) := Or.inl ⟨rfl, Or.inl rfl⟩
    have reflected : (reflectTile k t).covers t.x (t.y + t.fullUpper.toNat) := by
      simp only [reflectTile, ite_eq_left inside]
      exact Or.inl ⟨rfl, Or.inl sameX.symm⟩
    exact reflect_ne t inside (a.property.unique _ (closed t ht) t ht _ _ reflected orig)

/-- Every nonempty rectangular board has an even number of L-tromino tilings. -/
theorem rectangle_even (w h : ℕ) (hw : 0 < w) (hh : 0 < h) : 2 ∣ rectangleCount w h := by
  classical
  let index := Fintype.equivFin (Tiling w h)
  let first (a : Tiling w h) := index a < index (flip hw a)
  have opposite (a : Tiling w h) : first (flip hw a) ↔ ¬first a := by
    change index (flip hw a) < index (flip hw (flip hw a)) ↔ ¬ index a < index (flip hw a)
    rw [flip_involutive hw a]
    have ne : index (flip hw a) ≠ index a := fun e => flip_no_fixed hw hh a (index.injective e)
    exact ⟨fun hlt => not_lt_of_gt hlt, fun hn => lt_of_le_of_ne (le_of_not_gt hn) ne⟩
  let pair : {a // first a} ≃ {a // ¬first a} :=
    ⟨fun a => ⟨flip hw a.val, fun h' => (opposite a.val).mp h' a.property⟩,
     fun a => ⟨flip hw a.val, (opposite a.val).mpr a.property⟩,
     fun a => Subtype.ext (flip_involutive hw a.val),
     fun a => Subtype.ext (flip_involutive hw a.val)⟩
  have total := Fintype.card_congr (Equiv.sumCompl first)
  rw [Fintype.card_sum, ← Fintype.card_congr pair] at total
  exact ⟨Fintype.card {a // first a}, by unfold rectangleCount; omega⟩

/-- The two requested fixed-width families, for all positive heights simultaneously. -/
theorem widths_ten_twelve (h : ℕ) (hh : 0 < h) :
    2 ∣ rectangleCount 10 h ∧ 2 ∣ rectangleCount 12 h :=
  ⟨rectangle_even 10 h (by decide) hh, rectangle_even 12 h (by decide) hh⟩

#print axioms rectangle_even
#print axioms widths_ten_twelve

end ReidLTromino

namespace ReidLTromino

/-- Combine the states at a list of exponents. A packed binary frontier uses
bitwise exclusive-or for the operation and the empty bitset for the identity. -/
def combineStates {V : Type*} (empty : V) (combine : V → V → V)
    (state : ℕ → V) : List ℕ → V
  | [] => empty
  | e :: es => combine (state e) (combineStates empty combine state es)

/-- The induction used for the scaled L. Index zero denotes height one.
The wide transfer preserves binary sums, and all exponents in the relation
see the same narrow seam functional. The finite certificate then suffices
to propagate zero parity to every height. -/
theorem seam_zero_of_transfer_certificate {V : Type*}
    (empty : V) (combine : V → V → V) (step : V → V)
    (wide : ℕ → V) (seam : ℕ → V → Bool)
    (stepEmpty : step empty = empty)
    (stepCombine : ∀ a b, step (combine a b) = combine (step a) (step b))
    (seamEmpty : ∀ n, seam n empty = false)
    (seamCombine : ∀ n a b, seam n (combine a b) = (seam n a ^^ seam n b))
    (advance : ∀ n, wide (n + 1) = step (wide n))
    (start period degree : ℕ) (exponents : List ℕ)
    (earlier : ∀ e ∈ exponents, e < degree)
    (pastStart : ∀ e ∈ exponents, start ≤ e)
    (aligned : ∀ e ∈ exponents, ∃ k, degree = e + k * period)
    (periodic : ∀ n, start ≤ n → seam (n + period) = seam n)
    (residual : wide degree = combineStates empty combine wide exponents)
    (initial : ∀ n < degree, seam n (wide n) = false) :
    ∀ n, seam n (wide n) = false := by
  have distribute (t : ℕ) (es : List ℕ) :
      step (combineStates empty combine (fun e => wide (e + t)) es) =
        combineStates empty combine (fun e => wide (e + (t + 1))) es := by
    induction es with
    | nil => exact stepEmpty
    | cons e es ih =>
      simp only [combineStates, stepCombine, ih, ← advance, Nat.add_assoc]
  have shifted (t : ℕ) : wide (degree + t) =
      combineStates empty combine (fun e => wide (e + t)) exponents := by
    induction t with
    | zero => simpa using residual
    | succ t ih =>
      rw [Nat.add_succ, advance, ih]
      exact distribute t exponents
  have vanish (n : ℕ) (f : ℕ → V) (es : List ℕ)
      (h : ∀ e ∈ es, seam n (f e) = false) :
      seam n (combineStates empty combine f es) = false := by
    induction es with
    | nil => exact seamEmpty n
    | cons e es ih =>
      rw [combineStates, seamCombine, h e (by simp), ih (fun e he => h e (by simp [he]))]
      rfl
  have repeatSeam (n k : ℕ) (hn : start ≤ n) :
      seam (n + k * period) = seam n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, periodic _ (by omega), ih]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall : n < degree
    · exact initial n hsmall
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hsmall)
      rw [shifted]
      apply vanish
      intro e he
      obtain ⟨k, hk⟩ := aligned e he
      have same : seam (degree + t) = seam (e + t) := by
        rw [show degree + t = (e + t) + k * period by omega]
        exact repeatSeam (e + t) k (by have := pastStart e he; omega)
      rw [same]
      exact ih (e + t) (by have := earlier e he; omega)

#print axioms seam_zero_of_transfer_certificate

end ReidLTromino

namespace ReidLTromino.ScaledL

/-! Each bit of a natural number is the parity at one occupancy mask. The
second component of a plane pair is the carry into the lower-left cell. -/

private def stripes : Nat → Nat → Nat → Nat
  | 0, _, mask => mask
  | k + 1, span, mask => stripes k (2*span) (mask ||| (mask <<< span))

private def laneMask (width j : Nat) :=
  let stride := 1 <<< j
  stripes (width - j - 2) (4 * stride) ((1 <<< stride) - 1)

def box (stride mask : Nat) (v : Nat × Nat) : Nat × Nat :=
  let a := v.1 &&& mask
  let b := (v.1 >>> stride) &&& mask
  let c := (v.1 >>> (2*stride)) &&& mask
  let d := (v.1 >>> (3*stride)) &&& mask
  let u := v.2 &&& mask
  let y := (v.2 >>> stride) &&& mask
  let z := (v.2 >>> (3*stride)) &&& mask
  (b ^^^ (y <<< stride) ^^^ (d <<< (2*stride)) ^^^ ((a ^^^ z) <<< (3*stride)),
   (a <<< stride) ^^^ (a <<< (2*stride)) ^^^ ((b ^^^ c ^^^ u) <<< (3*stride)))

def pairXor (a b : Nat × Nat) : Nat × Nat :=
  (a.1 ^^^ b.1, a.2 ^^^ b.2)


/-- Delete each of the four corners of a two-by-two box. With bits ordered
upper left, upper right, lower left, lower right, only the last corner is
necessarily free before processing this box. -/
def localOutputs (incoming : Nat) : List Nat :=
  let tiles := (List.range 4).reverse.map (fun hole => 15 ^^^ (1 <<< hole))
  (0 :: tiles).filterMap fun tile =>
    let used := incoming ||| tile
    if (incoming &&& tile) = 0 ∧ used.testBit 0 = true then
      some ((used.testBit 2).toNat + 2 * (used.testBit 1).toNat +
        4 * (used.testBit 3).toNat)
    else none

theorem local_transition_table : (List.range 8).map localOutputs =
    [[3,6,5], [0,7], [7], [2], [7], [1], [], [3]] := by decide

def localBasis (s : Nat) : Nat × Nat :=
  if s < 4 then (1 <<< (s % 4), 0) else (0, 1 <<< (s % 4))

/-- A single lane of the packed transfer agrees on every basis state with
the mod-two sum of all its geometrically legal successors. -/
theorem local_box_matches_placements :
    (List.range 8).map (fun s => box 1 1 (localBasis s)) =
    (List.range 8).map (fun s => (localOutputs s).foldr
      (fun out acc => pairXor (localBasis out) acc) (0, 0)) := by decide

#print axioms local_transition_table
#print axioms local_box_matches_placements

private theorem box_add (s m : Nat) (a b : Nat × Nat) :
    box s m (pairXor a b) = pairXor (box s m a) (box s m b) := by
  unfold box pairXor
  simp only [Nat.and_xor_distrib_right, Nat.shiftRight_xor_distrib, Nat.shiftLeft_xor_distrib]
  congr 1 <;> ac_rfl

private def sweep (w : Nat) (v : Nat × Nat) : Nat → Nat × Nat
  | 0 => v
  | j + 1 => box (1 <<< j) (laneMask w j) (sweep w v j)

private theorem sweep_add (w : Nat) (a b : Nat × Nat) (j : Nat) :
    sweep w (pairXor a b) j = pairXor (sweep w a j) (sweep w b j) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [sweep, ih, box_add]

/-- One complete width-w transfer on packed frontiers. -/
def rowTransfer (w v : Nat) : Nat :=
  let pq := sweep w (v, 0) (w-1)
  let high := 1 <<< (w-1)
  (pq.1 >>> high) ^^^ ((pq.2 >>> high) <<< high)

private theorem transfer_add (w a b : Nat) :
    rowTransfer w (a ^^^ b) = rowTransfer w a ^^^ rowTransfer w b := by
  have hin : (a ^^^ b, 0) = pairXor (a, 0) (b, 0) := by simp [pairXor]
  unfold rowTransfer
  rw [hin, sweep_add]
  simp only [pairXor, Nat.shiftRight_xor_distrib, Nat.shiftLeft_xor_distrib]
  ac_rfl

private theorem transfer_empty (w : Nat) : rowTransfer w 0 = 0 := by
  simpa using transfer_add w 0 0

/-- The empty input frontier has its sole nonzero bit at the empty mask. -/
def frontier (w : Nat) : Nat → Nat
  | 0 => 1
  | h+1 => rowTransfer w (frontier w h)

private def reverseSteps (m v : Nat) : Nat → Nat
  | 0 => v
  | j+1 =>
    let a := reverseSteps m v j
    let stride := 1 <<< j
    let mask := stripes (m - j - 1) (2*stride) ((1 <<< stride) - 1)
    ((a &&& mask) <<< stride) ^^^ ((a >>> stride) &&& mask)

private def reverseBits (m v : Nat) := reverseSteps m v m

private def xorFold (u : Nat) : Nat → Nat
  | 0 => u
  | j+1 => let a := xorFold u j; a ^^^ (a >>> (1 <<< j))

private theorem xorFold_add (a b k : Nat) :
    xorFold (a ^^^ b) k = xorFold a k ^^^ xorFold b k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [xorFold, ih, Nat.shiftRight_xor_distrib]
    ac_rfl

/-- Pair a wide frontier with the complementary occupied masks on the first
narrow row. After masking, at most 2^m bits contribute. -/
def seamProbe (m narrow wide : Nat) : Bool :=
  (xorFold (wide &&& reverseBits m narrow) m).testBit 0

private theorem probe_add (m narrow a b : Nat) :
    seamProbe m narrow (a ^^^ b) = (seamProbe m narrow a ^^ seamProbe m narrow b) := by
  simp only [seamProbe, Nat.and_xor_distrib_right, xorFold_add, Nat.testBit_xor]

private theorem probe_empty (m v : Nat) : seamProbe m v 0 = false := by
  simpa only [Nat.xor_zero, Bool.xor_self] using probe_add m v 0 0

/-- Parity from the seam of the scaled L at positive height h+1. -/
def parity (m h : Nat) : Bool := seamProbe m (frontier m h) (frontier (2*m) (h+1))

private theorem frontier_period {m k p : Nat}
    (same : frontier m (k+p) = frontier m k) (n : Nat) (hn : k ≤ n) :
    frontier m (n+p) = frontier m n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction t with
  | zero => simpa using same
  | succ t ih =>
    calc
      frontier m (k + (t+1) + p) = rowTransfer m (frontier m (k+t+p)) := by
        rw [show k + (t+1) + p = (k+t+p)+1 by omega]
        <;> rfl
      _ = rowTransfer m (frontier m (k+t)) := congrArg (rowTransfer m) (ih (by omega))
      _ = frontier m (k + (t+1)) := rfl

/-- Reduce the infinite family to the narrow repetition, a complete wide
frontier identity and a finite interval of seam pairings. -/
private theorem of_data (m k p d : Nat) (es : List Nat)
    (order : es.all (fun e => decide (e < d ∧ k ≤ e ∧ (d-e) % p = 0)) = true)
    (rep : frontier m (k+p) = frontier m k)
    (rel : frontier (2*m) (d+1) =
      combineStates 0 Nat.xor (fun e => frontier (2*m) (e+1)) es)
    (base : ∀ n < d, parity m n = false) : ∀ n, parity m n = false := by
  have H (e) (he : e ∈ es) : e < d ∧ k ≤ e ∧ (d-e) % p = 0 :=
    of_decide_eq_true (List.all_eq_true.mp order e he)
  have aligned (e) (he : e ∈ es) : ∃ j, d = e + j*p := by
    obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero (H e he).2.2
    exact ⟨j, by rw [Nat.mul_comm j p]; have := (H e he).1; omega⟩
  exact seam_zero_of_transfer_certificate 0 Nat.xor (rowTransfer (2*m))
    (fun n => frontier (2*m) (n+1)) (fun n => seamProbe m (frontier m n))
    (transfer_empty _) (transfer_add _) (fun _ => probe_empty _ _)
    (fun _ => probe_add _ _) (fun _ => rfl) k p d es (fun e h => (H e h).1) (fun e h => (H e h).2.1) aligned
    (fun n hn => congrArg (seamProbe m) (frontier_period rep n hn)) rel base

/-! The following small proof combinators allow each row to be checked in
isolation. Numerical frontiers proposed by the evaluator enter the proof
only after the kernel verifies a reflexivity proof for the actual transfer. -/

private theorem nextRow (w i a b : Nat) (old : frontier w i = a)
    (move : rowTransfer w a = b) : frontier w (i+1) = b :=
  (congrArg (rowTransfer w) old).trans move

private theorem oneSeam (m i a b : Nat) (n : frontier m i = a)
    (w : frontier (2*m) (i+1) = b) (z : seamProbe m a b = false) :
    parity m i = false := by simpa only [parity, n, w] using z

private def prefixZero (m k : Nat) := ∀ i < k, parity m i = false

private theorem zeroPrefix (m : Nat) : prefixZero m 0 := by intro i h; omega

private theorem nextPrefix (m k : Nat) (prev : prefixZero m k)
    (h : parity m k = false) : prefixZero m (k+1) := by
  intro i hi
  by_cases e : i = k
  · simpa [e] using h
  · exact prev i (by omega)

private def residualValue (w : Nat) (es : List Nat) :=
  combineStates 0 Nat.xor (fun e => frontier w (e+1)) es

private theorem nextResidual (w e a b c : Nat) (es : List Nat)
    (r : frontier w (e+1) = a) (s : residualValue w es = b)
    (v : a ^^^ b = c) : residualValue w (e::es) = c := by
  change frontier w (e+1) ^^^ residualValue w es = c
  rw [r,s,v]

private theorem sameValue (a b v : Nat) (x : a = v) (y : b = v) : a = b := x.trans y.symm

end ReidLTromino.ScaledL

namespace ReidLTromino.ScaledL

open Lean Elab Command Meta in
private meta def recordProof (name : Name) (type proof : Expr) : Term.TermElabM Expr := do
  addDecl (.thmDecl { name, type, value := proof, levelParams := [] })
  return mkConst name


/-- Produce a candidate row with the disjoint-lane bit operations. The kernel
compares this value to the mathematical row transfer before it can be used. -/
private meta def candidateRow (w v : Nat) : Nat := Id.run do
  let mut p := v
  let mut q := 0
  for j in [:w-1] do
    let s := 1 <<< j
    let mut mask := (1 <<< s) - 1
    let mut span := 4*s
    for _ in [:w-j-2] do
      mask := mask ||| (mask <<< span)
      span := span*2
    let a := p &&& mask
    let b := (p >>> s) &&& mask
    let c := (p >>> (2*s)) &&& mask
    let d := (p >>> (3*s)) &&& mask
    let u := q &&& mask
    let y := (q >>> s) &&& mask
    let z := (q >>> (3*s)) &&& mask
    p := b ||| (y <<< s) ||| (d <<< (2*s)) ||| ((a ^^^ z) <<< (3*s))
    q := (a <<< s) ||| (a <<< (2*s)) ||| ((b ^^^ c ^^^ u) <<< (3*s))
  let h := 1 <<< (w-1)
  return (p >>> h) ||| ((q >>> h) <<< h)

open Lean Elab Command Meta in
private meta def certifyRows (w last : Nat) : Term.TermElabM (Array (Nat × Expr)) := do
  let w' := mkRawNatLit w
  let one := mkRawNatLit 1
  let mut rows := #[(1, ← mkEqRefl one)]
  let f := mkApp (mkConst ``frontier) w'
  for i in [:last] do
    let (old, proof) := rows.back!
    let v := candidateRow w old
    let v' := mkRawNatLit v
    let step := mkAppN (mkConst ``nextRow)
      #[w', mkRawNatLit i, mkRawNatLit old, v', proof, ← mkEqRefl v']
    let target ← mkEq (mkApp f (mkRawNatLit (i+1))) v'
    let name := (`ReidLTromino.ScaledL.checkedRow).str (s!"w{w}h{i+1}")
    let h ← recordProof (mkPrivateName (← getEnv) name) target step
    rows := rows.push (v, h)
  return rows

/- Check each numeric row by kernel reduction, then assemble the prefix and
the wide identity from those row theorems. The largest state for width 24
contains 16,777,216 coefficients. Splitting the work at row boundaries lets
the kernel discard the temporary values from each reduction. -/
open Lean Elab Command Meta in
elab "certifyScaledL " mLit:num kLit:num pLit:num " [" heights:num,+ "]" : command => do
  let m := mLit.getNat
  let k := kLit.getNat
  let p := pLit.getNat
  liftTermElabM do
    let hs := (heights.getElems.map (·.getNat)).toList
    let d := hs.getLast!.pred
    let es := (hs.dropLast).map Nat.pred
    let m' := mkRawNatLit m
    let w' := mkRawNatLit (2*m)
    let k' := mkRawNatLit k
    let p' := mkRawNatLit p
    let d' := mkRawNatLit d
    let nl := mkConst ``Nat
    let wide ← certifyRows (2*m) (d+1)
    let narrow ← certifyRows m (max d (k+p))
    let mut prefixProof := mkApp (mkConst ``zeroPrefix) m'
    for i in [:d] do
      let (a, ha) := narrow[i]!
      let (b, hb) := wide[i+1]!
      let z := mkAppN (mkConst ``oneSeam) #[m', mkRawNatLit i, mkRawNatLit a, mkRawNatLit b,
        ha, hb, ← mkEqRefl (mkConst ``Bool.false)]
      let step := mkAppN (mkConst ``nextPrefix) #[m', mkRawNatLit i, prefixProof, z]
      let name := (`ReidLTromino.ScaledL.checkedPrefix).str (s!"m{m}h{i+1}")
      prefixProof ← recordProof (mkPrivateName (← getEnv) name) (mkApp2 (mkConst ``prefixZero) m' (mkRawNatLit (i+1))) step
    let mut tail : List Nat := []
    let mut value := 0
    let mut residual ← mkEqRefl (mkRawNatLit 0)
    for e in es.reverse do
      let (a, ha) := wide[e+1]!
      let newValue := a ^^^ value
      let t ← mkListLit nl (tail.map mkRawNatLit)
      residual := mkAppN (mkConst ``nextResidual) #[w', mkRawNatLit e, mkRawNatLit a,
        mkRawNatLit value, mkRawNatLit newValue, t, ha, residual, ← mkEqRefl (mkRawNatLit newValue)]
      tail := e :: tail
      value := newValue
    let (v, initialRow) := narrow[k]!
    let (_, repeatedRow) := narrow[k+p]!
    let f := mkConst ``frontier
    let rep := mkAppN (mkConst ``sameValue) #[mkApp2 f m' (mkRawNatLit (k+p)), mkApp2 f m' k',
      mkRawNatLit v, repeatedRow, initialRow]
    let t ← mkListLit nl (es.map mkRawNatLit)
    let rel := mkAppN (mkConst ``sameValue) #[mkApp2 f w' (mkRawNatLit (d+1)),
      mkApp2 (mkConst ``residualValue) w' t, mkRawNatLit value, wide[d+1]!.2, residual]
    let proof := mkAppN (mkConst ``of_data) #[m', k', p', d', t,
      ← mkEqRefl (mkConst ``Bool.true), rep, rel, prefixProof]
    let name := (`ReidLTromino.ScaledL).str s!"width{m}_transfer_even"
    let type ← withLocalDeclD `h nl fun h => do
      mkForallFVars #[h] (← mkEq (mkApp2 (mkConst ``parity) m' h) (mkConst ``Bool.false))
    discard <| recordProof name type proof

end ReidLTromino.ScaledL

namespace ReidLTromino.ScaledL

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
certifyScaledL 10 5 6 [10,16,40,58,64,76,82,88,94,100]

#print axioms width10_transfer_even

end ReidLTromino.ScaledL

namespace ReidLTromino.ScaledL

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
certifyScaledL 12 4 4 [68,80,84,104,116,120,128,144,156,160,164,168,184,188,192,196,200,212,216,224]

#print axioms width12_transfer_even

end ReidLTromino.ScaledL
