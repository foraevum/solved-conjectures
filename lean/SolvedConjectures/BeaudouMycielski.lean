import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum

set_option Elab.async false

namespace BeaudouMycielski

open SimpleGraph

/-- Each odd closed walk has length at least the specified bound. -/
def OddGirthAtLeast {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ (x : V) (w : G.Walk x x), w.length % 2 = 1 → m ≤ w.length

/-- A perfect elimination ordering in reverse, with cliques of at most two older neighbors. -/
inductive EarlierNeighbors {V : Type*} (H : SimpleGraph V) (rank : V → ℕ) (v : V) : Prop
  | empty (cover : ∀ u, rank u < rank v → H.Adj u v → False)
  | one (a : V) (ha : rank a < rank v)
      (cover : ∀ u, rank u < rank v → H.Adj u v → u = a)
  | two (a b : V) (ha : rank a < rank v) (hb : rank b < rank v) (edge : H.Adj a b)
      (cover : ∀ u, rank u < rank v → H.Adj u v → u = a ∨ u = b)

/-- A finite partial 2-tree, in the chordal completion presentation of treewidth at most two.
The ordering is recorded on the original vertex type, including for disconnected graphs. -/
def IsPartialTwoTree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (H : SimpleGraph V) (rank : V → ℕ) (n : ℕ), G ≤ H ∧ Function.Injective rank ∧
    (∀ v, rank v < n) ∧ ∀ v, EarlierNeighbors H rank v

/-- Numeric conditions on three positive edge labels. -/
structure GoodTriple (k p q r : ℕ) : Prop where
  p_pos : 0 < p
  q_pos : 0 < q
  r_pos : 0 < r
  p_le : p ≤ k
  q_le : q ≤ k
  r_le : r ≤ k
  tri_p : p ≤ q + r
  tri_q : q ≤ p + r
  tri_r : r ≤ p + q
  perimeter : (p+q+r) % 2 = 0 ∨ 2*k+1 ≤ p+q+r

/-- Unreachable pairs take the cap itself. -/
noncomputable def capped {V : Type*} (G : SimpleGraph V) (k : ℕ) (x y : V) : ℕ := by
  classical exact if G.Reachable x y then min k (G.dist x y) else k

private theorem cap_comm {V : Type*} (G : SimpleGraph V) (k : ℕ) (a b : V) :
    capped G k a b = capped G k b a := by
  classical
  simp only [capped, dist_comm (G := G) (u := a) (v := b), reachable_comm (u := a) (v := b)]

private theorem cap_le {V : Type*} (G : SimpleGraph V) (k : ℕ) (a b : V) :
    capped G k a b ≤ k := by
  classical
  unfold capped
  split <;> simp

private theorem cap_pos {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) {a b : V}
    (h : a ≠ b) : 0 < capped G k a b := by
  classical
  unfold capped
  split_ifs with hr
  · exact lt_min hk (Nat.pos_of_ne_zero fun hz ↦ h (hr.dist_eq_zero_iff.mp hz))
  · exact hk

private theorem cap_triangle {V : Type*} (G : SimpleGraph V) (k : ℕ) (a b c : V) :
    capped G k a c ≤ capped G k a b + capped G k b c := by
  classical
  have hh := cap_le G k a c
  by_cases hab : G.Reachable a b
  · by_cases hbc : G.Reachable b c
    · have := hab.dist_triangle_left c
      simp only [capped, ite_eq_left hab, ite_eq_left hbc, ite_eq_left (hab.trans hbc)]
      omega
    · simp [capped, hbc, hab, show ¬G.Reachable a c from fun h ↦ hbc (hab.symm.trans h)]
  · rw [show capped G k a b = k by simp [capped, hab]]
    omega

private theorem cap_walk {V : Type*} {G : SimpleGraph V} {k : ℕ} {a b : V}
    (h : capped G k a b < k) : ∃ w : G.Walk a b, w.length = capped G k a b := by
  classical
  by_cases hr : G.Reachable a b
  · obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    have he : min k (G.dist a b) < k := by simpa [capped, hr] using h
    refine ⟨w, ?_⟩
    simp only [capped, ite_eq_left hr, hw]
    omega
  · simp [capped, hr] at h

theorem capped_good {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 0 < k)
    (hg : OddGirthAtLeast G (2*k+1)) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    GoodTriple k (capped G k a b) (capped G k a c) (capped G k b c) := by
  have t₁ := cap_triangle G k a c b
  rw [cap_comm G k c b] at t₁
  have t₂ := cap_triangle G k a b c
  have t₃ := cap_triangle G k b a c
  rw [cap_comm G k b a] at t₃
  have p := cap_le G k a b
  have q := cap_le G k a c
  have r := cap_le G k b c
  refine ⟨cap_pos G hk hab, cap_pos G hk hac, cap_pos G hk hbc, p, q, r, t₁, t₂, t₃, ?_⟩
  by_contra! bad
  obtain ⟨u, hu⟩ := cap_walk (G := G) (a := a) (b := b) (k := k) (by omega)
  obtain ⟨v, hv⟩ := cap_walk (G := G) (a := a) (b := c) (k := k) (by omega)
  obtain ⟨w, hw⟩ := cap_walk (G := G) (a := b) (b := c) (k := k) (by omega)
  have len : ((u.append w).append v.reverse).length =
      capped G k a b + capped G k a c + capped G k b c := by
    simp [Walk.length_append, hu, hv, hw, Nat.add_comm, Nat.add_left_comm]
  have := hg a ((u.append w).append v.reverse) (by rw [len]; omega)
  omega

/-- Ordered distance extension data on a nonempty target. -/
structure ExtensionSystem (T : Type*) (k : ℕ) where
  seed : T
  label : T → T → ℕ → Prop
  symm : ∀ {x y p}, label x y p → label y x p
  sphere : ∀ x q, 0 < q → q ≤ k → ∃ z, label x z q
  extendPair : ∀ {x y p q r}, label x y p → GoodTriple k p q r →
    ∃ z, label x z q ∧ label y z r

/-- A labeling of every edge of a partial 2-tree by its capped source distance. -/
theorem partialTwoTree_labels {V T : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 0 < k)
    (ht : IsPartialTwoTree G) (hg : OddGirthAtLeast G (2*k+1)) (S : ExtensionSystem T k) :
    ∃ f : V → T, ∀ ⦃u v⦄, G.Adj u v → S.label (f u) (f v) 1 := by
  classical
  obtain ⟨H, rank, n, hGH, hinj, hbound, horder⟩ := ht
  let Valid (f : V → T) (j : ℕ) := ∀ a b, rank a < j → rank b < j → H.Adj a b →
    S.label (f a) (f b) (capped G k a b)
  have build (j : ℕ) : ∃ f : V → T, Valid f j := by
    induction j with
    | zero => exact ⟨fun _ ↦ S.seed, by intro a b ha; omega⟩
    | succ j ih =>
      obtain ⟨f, hf⟩ := ih
      by_cases hit : ∃ v, rank v = j
      · obtain ⟨v, hv⟩ := hit
        have localLabel : ∃ z, ∀ u, rank u < j → H.Adj u v →
            S.label (f u) z (capped G k u v) := by
          cases horder v with
          | empty cover =>
            exact ⟨S.seed, fun u hu h ↦ (cover u (by omega) h).elim⟩
          | one a ha cover =>
            obtain ⟨z,hz⟩ := S.sphere (f a) (capped G k a v)
              (cap_pos G hk (fun e ↦ (ne_of_lt ha) (congrArg rank e))) (cap_le G k a v)
            exact ⟨z, fun u hu h ↦ cover u (by omega) h ▸ hz⟩
          | two a b ha hb edge cover =>
            have good := capped_good G hk hg edge.ne
              (fun e ↦ (ne_of_lt ha) (congrArg rank e)) (fun e ↦ (ne_of_lt hb) (congrArg rank e))
            obtain ⟨z, hza, hzb⟩ := S.extendPair (hf a b (by omega) (by omega) edge) good
            refine ⟨z, fun u hu h ↦ ?_⟩
            rcases cover u (by omega) h with rfl | rfl
            · exact hza
            · exact hzb
        obtain ⟨z,hz⟩ := localLabel
        refine ⟨Function.update f v z, fun a b ha hb edge ↦ ?_⟩
        by_cases ea : a = v
        · subst a
          have eb : b ≠ v := edge.ne.symm
          have hlt : rank b < j := by
            exact lt_of_le_of_ne (Nat.le_of_lt_succ hb) (fun h ↦ eb (hinj (h.trans hv.symm)))
          rw [Function.update_self, Function.update_of_ne eb, cap_comm G k v b]
          exact S.symm (hz b hlt edge.symm)
        · rw [Function.update_of_ne ea]
          have hla : rank a < j := by
            exact lt_of_le_of_ne (Nat.le_of_lt_succ ha) (fun h ↦ ea (hinj (h.trans hv.symm)))
          by_cases eb : b = v
          · subst b
            rw [Function.update_self]
            exact hz a hla edge
          · rw [Function.update_of_ne eb]
            apply hf a b hla _ edge
            exact lt_of_le_of_ne (Nat.le_of_lt_succ hb) (fun h ↦ eb (hinj (h.trans hv.symm)))
      · refine ⟨f, fun a b ha hb edge ↦ hf a b ?_ ?_ edge⟩
        · exact lt_of_le_of_ne (Nat.le_of_lt_succ ha) (fun h ↦ hit ⟨a, h⟩)
        · exact lt_of_le_of_ne (Nat.le_of_lt_succ hb) (fun h ↦ hit ⟨b, h⟩)
  obtain ⟨f, hf⟩ := build n
  refine ⟨f, fun {a b} edge ↦ ?_⟩
  have hc : capped G k a b = 1 := by
    simp [capped, edge.reachable, dist_eq_one_iff_adj.mpr edge, Nat.min_eq_right hk]
  exact hc ▸ hf a b (hbound a) (hbound b) (hGH edge)

#print axioms partialTwoTree_labels

end BeaudouMycielski


namespace BeaudouMycielski

/-- A chord records the two boundary gaps of a cyclic interval up to complement. -/
abbrev Chord (k : ℕ) := Sym2 (ZMod (2*k+1))

/-- Unordered boundary positions reduced modulo the circumference. -/
def chord (k a b : ℕ) : Chord k := s((a : ZMod (2*k+1)), (b : ZMod (2*k+1)))

/-- The six ordered decompositions of four cyclically ordered endpoints into two chords. -/
def ChordPairing (k a b c d : ℕ) (x y : Chord k) : Prop :=
  (x = chord k a b ∧ y = chord k c d) ∨ (x = chord k c d ∧ y = chord k a b) ∨
  (x = chord k a c ∧ y = chord k b d) ∨ (x = chord k b d ∧ y = chord k a c) ∨
  (x = chord k a d ∧ y = chord k b c) ∨ (x = chord k b c ∧ y = chord k a d)

/-- The two alternating gap totals are the two complementary Hamming distances. -/
def ChordLabel (k : ℕ) (x y : Chord k) (p : ℕ) : Prop :=
  ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ a + (2*k+1) ∧
    ChordPairing k a b c d x y ∧
    (p = (b-a)+(d-c) ∨ p = (c-b)+(a+(2*k+1)-d))

end BeaudouMycielski

namespace BeaudouMycielski

open SimpleGraph

/-- The pole and the k layers of the generalized Mycielski construction.
Layer zero is adjacent to the pole. The last layer carries the base graph. -/
abbrev MyVertex (k : ℕ) (V : Type*) := Option (Fin k × V)

def levelAdjacent (k i j : ℕ) : Prop :=
  i + 1 = j ∨ j + 1 = i ∨ (i + 1 = k ∧ j + 1 = k)

def mycielskiAdj {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    MyVertex k V → MyVertex k V → Prop
  | none, none => False
  | none, some (i, _) | some (i, _), none => i.val = 0
  | some (i, x), some (j, y) => levelAdjacent k i j ∧ G.Adj x y

/-- For k = 2 this is the ordinary Mycielski construction on any simple graph. -/
def generalizedMycielski {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph (MyVertex k V) where
  Adj := mycielskiAdj G k
  symm := by
    constructor
    rintro (_ | ⟨i, x⟩) (_ | ⟨j, y⟩) h
    · exact h
    · exact h
    · exact h
    · obtain ⟨hh,he⟩ := h
      refine ⟨?_, he.symm⟩
      unfold levelAdjacent at *
      omega
  loopless := by
    constructor
    rintro (_ | ⟨i, x⟩) h
    · exact h
    · exact (G.loopless.irrefl x) h.2

/-- The cyclic base on residues, with consecutive residues adjacent. -/
def cyclicBase (k : ℕ) (hk : 0 < k) : SimpleGraph (ZMod (2*k+1)) where
  Adj x y := x + 1 = y ∨ y + 1 = x
  symm.symm _ _ := Or.symm
  loopless := by
    constructor
    intro x h
    have nz : (1 : ZMod (2*k+1)) ≠ 0 := by
      intro he
      have he' := congrArg ZMod.val he
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at he'
      omega
    rcases h with h | h <;> exact nz (add_left_cancel (show x + 1 = x + 0 by simpa only [add_zero] using h))

abbrev target (k : ℕ) (hk : 0 < k) := generalizedMycielski (cyclicBase k hk) k

private def shortArc (k : ℕ) (x y : ZMod (2*k+1)) : ℕ :=
  min (y-x).val (x-y).val

private theorem shortArc_value (k a b : ℕ) (hab : a ≤ b) (hspan : b ≤ a+(2*k+1)) :
    shortArc k a b = min (b-a) (a+(2*k+1)-b) := by
  let m := 2*k+1
  have h₁ : (b : ZMod (2*k+1)) - a = ((b-a : ℕ) : ZMod (2*k+1)) := (Nat.cast_sub hab).symm
  have h₂ : (a : ZMod (2*k+1)) - b = ((a+(2*k+1)-b : ℕ) : ZMod (2*k+1)) := by
    rw [Nat.cast_sub hspan, Nat.cast_add, ZMod.natCast_self, add_zero]
  simp only [shortArc, h₁, h₂, ZMod.val_natCast]
  by_cases e₁ : b = a
  · subst b
    simp
  by_cases e₂ : b = a+(2*k+1)
  · subst b
    simp
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private def fromArc (k t : ℕ) (c : ZMod (2*k+1)) : MyVertex k (ZMod (2*k+1)) :=
  if h : 0 < t ∧ t ≤ k then some (⟨t-1, by omega⟩, c) else none

def projectChord (k : ℕ) : Chord k → MyVertex k (ZMod (2*k+1)) :=
  Sym2.lift ⟨fun x y ↦ fromArc k (shortArc k x y) (x+y), by
    intro x y
    simp only [shortArc, min_comm (y-x).val (x-y).val, add_comm x y]⟩

private theorem project_value (k a b : ℕ) (hab : a ≤ b) (hspan : b ≤ a+(2*k+1)) :
    projectChord k (chord k a b) =
      fromArc k (min (b-a) (a+(2*k+1)-b)) ((a+b : ℕ) : ZMod (2*k+1)) := by
  simp only [projectChord, chord, Sym2.lift_mk, shortArc_value k a b hab hspan, Nat.cast_add]

/-- Neighboring longitudes differ by one, including across the cyclic seam. -/
private theorem cyclicAdj_of_gap (k : ℕ) (hk : 0 < k) (u v : ℕ)
    (h : u+1 = v ∨ v+1 = u ∨ u+1 = v+(2*k+1) ∨ v+1 = u+(2*k+1) ∨
      u+1+(2*k+1) = v ∨ v+1+(2*k+1) = u) :
    (cyclicBase k hk).Adj u v := by
  change (u : ZMod (2*k+1)) + 1 = v ∨ (v : ZMod (2*k+1)) + 1 = u
  have zero : ((2*k : ℕ) : ZMod (2*k+1)) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using ZMod.natCast_self (2*k+1)
  rcases h with h|h|h|h|h|h
  all_goals have e := congrArg (fun t : ℕ ↦ (t : ZMod (2*k+1))) h
  all_goals simp only [Nat.cast_add, Nat.cast_one, zero, add_zero] at e
  all_goals first | exact Or.inl e | exact Or.inr e

private theorem fromArc_adj (k : ℕ) (hk : 0 < k) (s t a b : ℕ) (hs : s ≤ k) (ht : t ≤ k)
    (h : (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) ∨
      ((s+1=t ∨ t+1=s ∨ (s=k ∧ t=k)) ∧ (cyclicBase k hk).Adj a b)) :
    (target k hk).Adj (fromArc k s a) (fromArc k t b) := by
  unfold fromArc
  split_ifs with h₁ h₂ h₂
  · change levelAdjacent k (s-1) (t-1) ∧ (cyclicBase k hk).Adj a b
    rcases h with h | h | ⟨hh, edge⟩
    · omega
    · omega
    · exact ⟨by unfold levelAdjacent; omega, edge⟩
  · change s-1 = 0
    rcases h with h | h | ⟨hh,_⟩ <;> omega
  · change t-1 = 0
    rcases h with h | h | ⟨hh,_⟩ <;> omega
  · change False
    rcases h with h | h | ⟨hh,_⟩ <;> omega

set_option maxHeartbeats 4000000 in
theorem chord_unit_adj (k : ℕ) (hk : 0 < k) {x y : Chord k} (h : ChordLabel k x y 1) :
    (target k hk).Adj (projectChord k x) (projectChord k y) := by
  obtain ⟨a,b,c,d,hab,hbc,hcd,hspan,hpair,hgap⟩ := h
  have alternatives : (b = a ∧ d = c + 1) ∨ (b = a+1 ∧ d = c) ∨
      (c = b ∧ d + 1 = a + (2*k+1)) ∨ (c = b+1 ∧ d = a+(2*k+1)) := by omega
  clear hgap
  rcases alternatives with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hwrap⟩ | ⟨rfl, rfl⟩
  all_goals rcases hpair with h|h|h|h|h|h
  all_goals obtain ⟨rfl,rfl⟩ := h
  all_goals rw [project_value _ _ _ (by omega) (by omega), project_value _ _ _ (by omega) (by omega)]
  all_goals apply fromArc_adj _ hk _ _ _ _ (by omega) (by omega)
  all_goals apply or_iff_not_imp_left.mpr
  all_goals intro case₁
  all_goals apply or_iff_not_imp_left.mpr
  all_goals intro case₂
  all_goals exact ⟨by omega, cyclicAdj_of_gap _ hk _ _ (by omega)⟩

#print axioms chord_unit_adj

end BeaudouMycielski

-- End of the source extension argument.

namespace BeaudouMycielski

theorem chordLabel_symm {k p : ℕ} {x y : Chord k} (h : ChordLabel k x y p) :
    ChordLabel k y x p := by
  obtain ⟨a,b,c,d,hab,hbc,hcd,hda,hpair,hp⟩ := h
  refine ⟨a,b,c,d,hab,hbc,hcd,hda,?_,hp⟩
  unfold ChordPairing at *
  tauto

/-- A prescribed label may use either lift of the second chord. -/
private def Fold (m q h : ℕ) : Prop := q = h ∨ q + h = m

private theorem foldedGap {m q h i j : ℕ} (hs : i+j=m) (hq : Fold m q h)
    (hh : h=i ∨ h=j) : q=i ∨ q=j := by
  unfold Fold at hq
  omega

/-- Positions are listed in cyclic order within one period. -/
private theorem labelFromGaps {k a b c d q h : ℕ} {x y : Chord k}
    (hab : a≤b) (hbc : b≤c) (hcd : c≤d) (hda : d≤a+(2*k+1))
    (hp : ChordPairing k a b c d x y) (hq : Fold (2*k+1) q h)
    (hh : h=(b-a)+(d-c) ∨ h=(c-b)+(a+(2*k+1)-d)) : ChordLabel k x y q :=
  ⟨a,b,c,d,hab,hbc,hcd,hda,hp,foldedGap (by omega) hq hh⟩

/-- Each certificate is obtained by writing down its four endpoints in order. -/
local macro "chord_gaps" a:term:max b:term:max c:term:max d:term:max w:ident : tactic =>
  `(tactic| (
    refine labelFromGaps (a:=$a) (b:=$b) (c:=$c) (d:=$d)
      (by omega) (by omega) (by omega) (by omega) ?_ $w ?_
    · unfold ChordPairing
      first | exact Or.inl ⟨rfl,rfl⟩
            | exact Or.inr (Or.inl ⟨rfl,rfl⟩)
            | exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
            | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))
    · omega))

/-- The blue count fits on one side whenever it is at most the longer blue gap. -/
private theorem disjointRectangle {k a b c d u v q r : ℕ}
    (hab : a≤b) (hbc : b≤c) (hcd : c≤d) (hda : d≤a+(2*k+1))
    (hu : u≤((b-a)+(d-c))) (hv : v≤((c-b)+(a+(2*k+1)-d)))
    (hhalf : v ≤ max (c-b) (a+(2*k+1)-d))
    (hq : Fold (2*k+1) q (u+v)) (hr : Fold (2*k+1) r (((b-a)+(d-c))-u+v)) :
    ∃ z, ChordLabel k (chord k a b) z q ∧ ChordLabel k (chord k c d) z r := by
  rw [Nat.max_def] at hhalf
  by_cases hR : u≤b-a <;> by_cases hB : v≤c-b
  · let l := (b-(b-a-u))
    let t := (b+v)
    refine ⟨chord k l t, ?_, ?_⟩
    · chord_gaps a (b-(b-a-u)) b (b+v) hq
    · chord_gaps (b-(b-a-u)) (b+v) c d hr
  · let l := (a+(b-a-u))
    let t := (a+(2*k+1)-v)
    have hh : v≤a+(2*k+1)-d := by split at hhalf <;> omega
    refine ⟨chord k l t, ?_, ?_⟩
    · chord_gaps a (a+(b-a-u)) b (a+(2*k+1)-v) hq
    · chord_gaps (a+(b-a-u)) c d (a+(2*k+1)-v) hr
  · let l := (c-v)
    let t := (c+(u-(b-a)))
    refine ⟨chord k l t, ?_, ?_⟩
    · chord_gaps a b (c-v) (c+(u-(b-a))) hq
    · chord_gaps (c-v) c (c+(u-(b-a))) d hr
  · let l := (d-(u-(b-a)))
    let t := (d+v)
    have hh : v≤a+(2*k+1)-d := by split at hhalf <;> omega
    refine ⟨chord k l t, ?_, ?_⟩
    · chord_gaps a b (d-(u-(b-a))) (d+v) hq
    · chord_gaps c (d-(u-(b-a))) d (d+v) hr

/-- Crossing chords allow both red and blue counts to vary over their full ranges. -/
private theorem crossingRectangle {k a b c d u v q r : ℕ}
    (hab : a≤b) (hbc : b≤c) (hcd : c≤d) (hda : d≤a+(2*k+1))
    (hu : u≤((b-a)+(d-c))) (hv : v≤((c-b)+(a+(2*k+1)-d)))
    (hq : Fold (2*k+1) q (u+v)) (hr : Fold (2*k+1) r (((b-a)+(d-c))-u+v)) :
    ∃ z, ChordLabel k (chord k a c) z q ∧ ChordLabel k (chord k b d) z r := by
  by_cases hR : u≤b-a <;> by_cases hB : v≤c-b
  · let l := (b-(b-a-u))
    let t := (b+(c-b-v))
    refine ⟨chord k l t, ?_, ?_⟩
    · chord_gaps a (b-(b-a-u)) (b+(c-b-v)) c hq
    · chord_gaps (b-(b-a-u)) b (b+(c-b-v)) d hr
  · let l := (a+(b-a-u))
    let t := (a+(2*k+1)-(v-(c-b)))
    refine ⟨chord k l t, ?_, ?_⟩
    · chord_gaps a (a+(b-a-u)) c (a+(2*k+1)-(v-(c-b))) hq
    · chord_gaps (a+(b-a-u)) b d (a+(2*k+1)-(v-(c-b))) hr
  · let l := (c-(c-b-v))
    let t := (c+(u-(b-a)))
    refine ⟨chord k l t, ?_, ?_⟩
    · chord_gaps a (c-(c-b-v)) c (c+(u-(b-a))) hq
    · chord_gaps b (c-(c-b-v)) (c+(u-(b-a))) d hr
  · let l := (d-(u-(b-a)))
    let t := (d+(v-(c-b)))
    refine ⟨chord k l t, ?_, ?_⟩
    · chord_gaps a c (d-(u-(b-a))) (d+(v-(c-b))) hq
    · chord_gaps b (d-(u-(b-a))) d (d+(v-(c-b))) hr

/-- The red count fits on one side whenever it is at most the longer red gap. -/
private theorem nestedRectangle {k a b c d u v q r : ℕ}
    (hab : a≤b) (hbc : b≤c) (hcd : c≤d) (hda : d≤a+(2*k+1))
    (hu : u≤((b-a)+(d-c))) (hv : v≤((c-b)+(a+(2*k+1)-d)))
    (hhalf : u ≤ max (b-a) (d-c))
    (hq : Fold (2*k+1) q (u+v)) (hr : Fold (2*k+1) r (((b-a)+(d-c))-u+v)) :
    ∃ z, ChordLabel k (chord k b c) z q ∧ ChordLabel k (chord k a d) z r := by
  rw [Nat.max_def] at hhalf
  by_cases hR : u≤b-a <;> by_cases hB : v≤c-b
  · let l := (b-u)
    let t := (b+(c-b-v))
    refine ⟨chord k l t, ?_, ?_⟩
    · chord_gaps (b-u) b (b+(c-b-v)) c hq
    · chord_gaps a (b-u) (b+(c-b-v)) d hr
  · let l := (a+u)
    let t := (a+(2*k+1)-(v-(c-b)))
    refine ⟨chord k l t, ?_, ?_⟩
    · chord_gaps (a+u) b c (a+(2*k+1)-(v-(c-b))) hq
    · chord_gaps a (a+u) d (a+(2*k+1)-(v-(c-b))) hr
  · let l := (c-(c-b-v))
    let t := (c+u)
    have hh : u≤d-c := by split at hhalf <;> omega
    refine ⟨chord k l t, ?_, ?_⟩
    · chord_gaps b (c-(c-b-v)) c (c+u) hq
    · chord_gaps a (c-(c-b-v)) (c+u) d hr
  · let l := (d-u)
    let t := (d+(v-(c-b)))
    have hh : u≤d-c := by split at hhalf <;> omega
    refine ⟨chord k l t, ?_, ?_⟩
    · chord_gaps b c (d-u) (d+(v-(c-b))) hq
    · chord_gaps a (d-u) d (d+(v-(c-b))) hr


private theorem complementaryCounts {k s t u v q r : ℕ} (hst : s+t=2*k+1)
    (hu : u≤s) (hv : v≤t) (hq : Fold (2*k+1) q (u+v))
    (hr : Fold (2*k+1) r (s-u+v)) :
    Fold (2*k+1) q ((s-u)+(t-v)) ∧ Fold (2*k+1) r (s-(s-u)+(t-v)) := by
  unfold Fold at *
  constructor <;> omega

/-- The four cyclic gaps alternate between positions where the two interval signs
differ and positions where they agree. We prescribe the number of flips on each. -/
private theorem chartRectangle {k a b c d u v q r : ℕ} {x y : Chord k}
    (hab : a≤b) (hbc : b≤c) (hcd : c≤d) (hda : d≤a+(2*k+1))
    (hp : ChordPairing k a b c d x y)
    (hu : u≤((b-a)+(d-c))) (hv : v≤((c-b)+(a+(2*k+1)-d)))
    (hq : Fold (2*k+1) q (u+v)) (hr : Fold (2*k+1) r (((b-a)+(d-c))-u+v)) :
    ∃ z, ChordLabel k x z q ∧ ChordLabel k y z r := by
  let s := (b-a)+(d-c)
  let t := (c-b)+(a+(2*k+1)-d)
  have hst : s+t=2*k+1 := by dsimp [s,t]; omega
  have disjointCase {i j Q R : ℕ} (hi : i≤s) (hj : j≤t)
      (hQ : Fold (2*k+1) Q (i+j)) (hR : Fold (2*k+1) R (s-i+j)) :
      ∃ z, ChordLabel k (chord k a b) z Q ∧ ChordLabel k (chord k c d) z R := by
    by_cases h : j≤max (c-b) (a+(2*k+1)-d)
    · exact disjointRectangle hab hbc hcd hda hi hj h hQ hR
    · obtain ⟨Q',R'⟩ := complementaryCounts hst hi hj hQ hR
      apply disjointRectangle hab hbc hcd hda (u:=s-i) (v:=t-j) (by omega) (by omega) _ Q' R'
      dsimp [t] at *
      rw [Nat.max_def] at h ⊢
      split <;> split at h <;> omega
  have nestedCase {i j Q R : ℕ} (hi : i≤s) (hj : j≤t)
      (hQ : Fold (2*k+1) Q (i+j)) (hR : Fold (2*k+1) R (s-i+j)) :
      ∃ z, ChordLabel k (chord k b c) z Q ∧ ChordLabel k (chord k a d) z R := by
    by_cases h : i≤max (b-a) (d-c)
    · exact nestedRectangle hab hbc hcd hda hi hj h hQ hR
    · obtain ⟨Q',R'⟩ := complementaryCounts hst hi hj hQ hR
      apply nestedRectangle hab hbc hcd hda (u:=s-i) (v:=t-j) (by omega) (by omega) _ Q' R'
      dsimp [s] at *
      rw [Nat.max_def] at h ⊢
      split <;> split at h <;> omega
  have hswap : Fold (2*k+1) q (s-(s-u)+v) := by
    rw [show s-(s-u)=u by omega]
    exact hq
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact disjointCase hu hv hq hr
  · obtain ⟨z, hz, hz'⟩ := disjointCase (i:=s-u) (by omega) hv hr hswap
    exact ⟨z,hz',hz⟩
  · exact crossingRectangle hab hbc hcd hda hu hv hq hr
  · obtain ⟨z, hz, hz'⟩ := crossingRectangle hab hbc hcd hda (u:=s-u) (by omega) hv hr hswap
    exact ⟨z,hz',hz⟩
  · obtain ⟨z, hz, hz'⟩ := nestedCase (i:=s-u) (by omega) hv hr hswap
    exact ⟨z,hz',hz⟩
  · exact nestedCase hu hv hq hr

/-- Admissibility provides the two flip counts for either order of the alternating gap totals. -/
private theorem goodCounts {k p q r s t : ℕ} (hst : s+t=2*k+1)
    (hp : p=s ∨ p=t) (hpK : p≤k) (hqK : q≤k) (hrK : r≤k)
    (hpt : p≤q+r) (hqt : q≤p+r) (hrt : r≤p+q)
    (hper : (p+q+r)%2=0 ∨ 2*k+1≤p+q+r) :
    ∃ u v, u≤s ∧ v≤t ∧ Fold (2*k+1) q (u+v) ∧ Fold (2*k+1) r (s-u+v) := by
  have lift : ∃ u v, u≤p ∧ v≤2*k+1-p ∧ u+v=q ∧ Fold (2*k+1) r (p-u+v) := by
    by_cases h : (p+q+r)%2=0
    · refine ⟨(p+q-r)/2,q-(p+q-r)/2,?_,?_,?_,Or.inl ?_⟩ <;> omega
    · refine ⟨(p+q-(2*k+1-r))/2,q-(p+q-(2*k+1-r))/2,?_,?_,?_,Or.inr ?_⟩ <;> omega
  obtain ⟨u,v,hu,hv,hq,hr⟩ := lift
  unfold Fold at *
  rcases hp with hp|hp
  · exact ⟨u,v,by omega,by omega,Or.inl (by omega),by omega⟩
  · exact ⟨v,u,by omega,by omega,Or.inl (by omega),by omega⟩

private theorem chordInterpolate {k p q r : ℕ} {x y : Chord k} (h : ChordLabel k x y p)
    (hpK : p≤k) (hqK : q≤k) (hrK : r≤k)
    (hpt : p≤q+r) (hqt : q≤p+r) (hrt : r≤p+q)
    (hper : (p+q+r)%2=0 ∨ 2*k+1≤p+q+r) :
    ∃ z, ChordLabel k x z q ∧ ChordLabel k y z r := by
  obtain ⟨a,b,c,d,hab,hbc,hcd,hda,hpair,hp⟩ := h
  obtain ⟨u,v,hu,hv,hq,hr⟩ := goodCounts (by omega) hp hpK hqK hrK hpt hqt hrt hper
  exact chartRectangle hab hbc hcd hda hpair hu hv hq hr

private theorem chordLabel_zero (k : ℕ) (x : Chord k) : ChordLabel k x x 0 := by
  induction x using Sym2.inductionOn with
  | _ a b =>
    have aux (i j : ZMod (2*k+1)) (h : i.val≤j.val) : ChordLabel k s(i,j) s(i,j) 0 := by
      have hj := j.val_lt
      refine ⟨i.val,i.val,j.val,j.val,le_rfl,h,le_rfl,by omega,?_,Or.inl (by omega)⟩
      exact Or.inr (Or.inr (Or.inl (by simp [chord])))
    by_cases h : a.val≤b.val
    · exact aux a b h
    · rw [Sym2.eq_swap (a:=a) (b:=b)]
      exact aux b a (by omega)

/-- All admissible ordered triples extend on the complementary-interval chord model. -/
theorem chordLabel_good {k p q r : ℕ} {x y : Chord k}
    (h : ChordLabel k x y p) (g : GoodTriple k p q r) :
    ∃ z, ChordLabel k x z q ∧ ChordLabel k y z r :=
  chordInterpolate h g.p_le g.q_le g.r_le g.tri_p g.tri_q g.tri_r g.perimeter

/-- The endpoint model supplies all local data needed by the partial 2-tree induction. -/
def chordExtensionSystem (k : ℕ) : ExtensionSystem (Chord k) k where
  seed := chord k 0 0
  label := ChordLabel k
  symm := chordLabel_symm
  sphere := by
    intro x q _ hq
    obtain ⟨z,hz,_⟩ := chordInterpolate (p:=0) (q:=q) (r:=q) (chordLabel_zero k x)
      (by omega) hq hq (by omega) (by omega) (by omega) (Or.inl (by omega))
    exact ⟨z,hz⟩
  extendPair := chordLabel_good

#print axioms chordLabel_good
#print axioms chordExtensionSystem

end BeaudouMycielski

-- End of the chord interpolation argument.
namespace BeaudouMycielski

/-- Every finite partial 2-tree of odd girth at least 2k+1 maps to the level-k
generalized Mycielski graph on the (2k+1)-cycle. -/
theorem mycielski_homomorphism_bound {V : Type*} (k : ℕ) (hk : 0 < k) (G : SimpleGraph V)
    (ht : IsPartialTwoTree G) (hg : OddGirthAtLeast G (2*k+1)) :
    Nonempty (G →g target k hk) := by
  obtain ⟨f, hf⟩ := partialTwoTree_labels hk ht hg (chordExtensionSystem k)
  exact ⟨⟨fun x ↦ projectChord k (f x), fun edge ↦ chord_unit_adj k hk (hf edge)⟩⟩

#print axioms mycielski_homomorphism_bound

end BeaudouMycielski
