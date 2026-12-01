import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Strict majorities of linear extensions

Gupta's Question 14, arXiv:2607.23926v2. The finite example uses three chains
of lengths 25, 5 and 4. A linear extension is a saturated path through their
admissible prefix triples. All counts use integer arithmetic.
-/

namespace GuptaPosetQ14

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-! The kernel below counts interleavings of a fixed six-point arm extension
with a chain. The distinguished chain point has i predecessors and l successors.
Exactly h arm points precede it. -/

def shuffleTerm (i l h : ℕ) : ℕ :=
  (i+h).choose h * (l+(6-h)).choose (6-h)

/-- Positions occupied by the arm entries in the two parts of a shuffle
split at the marked chain point. Each choice specifies one interleaving. -/
def shufflePositions (i l h : ℕ) :
    Finset (Finset (Fin (i+h)) × Finset (Fin (l+(6-h)))) :=
  ((Finset.univ : Finset (Fin (i+h))).powersetCard h).product
    ((Finset.univ : Finset (Fin (l+(6-h)))).powersetCard (6-h))

theorem card_shufflePositions (i l h : ℕ) :
    (shufflePositions i l h).card = shuffleTerm i l h := by
  simp [shufflePositions, shuffleTerm, Finset.card_powersetCard]

def scaledTerm (i l h : ℕ) : ℕ :=
  ((6 : ℕ).choose h) * (i+1).ascFactorial h * (l+1).ascFactorial (6-h)

private theorem scale_shuffleTerm (i l h : ℕ) (hh : h ≤ 6) :
    720 * shuffleTerm i l h = scaledTerm i l h := by
  unfold scaledTerm shuffleTerm
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose]
  have eq : ((6 : ℕ).choose h) * h.factorial * (6-h).factorial = 720 := by
    exact (Nat.choose_mul_factorial_mul_factorial hh).trans (by decide)
  rw [← eq]
  ring

private theorem scaledTerm_mono (i l t h : ℕ) (ht : l ≤ t) :
    scaledTerm i l h ≤ scaledTerm i t h := by
  unfold scaledTerm
  gcongr

def aBefore (i l : ℕ) : ℕ :=
  1 * shuffleTerm i l 2 + 3 * shuffleTerm i l 3 + 6 * shuffleTerm i l 4 + 10 * shuffleTerm i l 5 + 10 * shuffleTerm i l 6

def aAfter (i l : ℕ) : ℕ :=
  10 * shuffleTerm i l 0 + 10 * shuffleTerm i l 1 + 9 * shuffleTerm i l 2 + 7 * shuffleTerm i l 3 + 4 * shuffleTerm i l 4

def bBefore (i l : ℕ) : ℕ :=
  1 * shuffleTerm i l 2 + 2 * shuffleTerm i l 3 + 3 * shuffleTerm i l 4 + 4 * shuffleTerm i l 5 + 5 * shuffleTerm i l 6

def bAfter (i l : ℕ) : ℕ :=
  5 * shuffleTerm i l 0 + 5 * shuffleTerm i l 1 + 4 * shuffleTerm i l 2 + 3 * shuffleTerm i l 3 + 2 * shuffleTerm i l 4 + 1 * shuffleTerm i l 5

def indexBefore (u v : ℕ) := 119000000 + 119*u + 120*v
def indexAfter (u v : ℕ) := 84999999 + 85*u + 84*v

private theorem aMargin (u v : ℕ) :
    2 * scaledTerm (indexBefore u v) (indexAfter u v + 203) 4 + 10 * scaledTerm (indexBefore u v) (indexAfter u v + 203) 5 + 10 * scaledTerm (indexBefore u v) (indexAfter u v + 203) 6 <
    10 * scaledTerm (indexBefore u v) (indexAfter u v) 0 + 10 * scaledTerm (indexBefore u v) (indexAfter u v) 1 + 8 * scaledTerm (indexBefore u v) (indexAfter u v) 2 + 4 * scaledTerm (indexBefore u v) (indexAfter u v) 3 := by
  simp only [scaledTerm, indexBefore, indexAfter]
  norm_num [Nat.ascFactorial_succ, Nat.ascFactorial_zero, Nat.choose]
  ring_nf
  omega

private theorem bMargin (u v : ℕ) :
    5 * scaledTerm (indexBefore u v) (indexAfter u v + 203) 0 + 5 * scaledTerm (indexBefore u v) (indexAfter u v + 203) 1 + 3 * scaledTerm (indexBefore u v) (indexAfter u v + 203) 2 + 1 * scaledTerm (indexBefore u v) (indexAfter u v + 203) 3 <
    1 * scaledTerm (indexBefore u v) (indexAfter u v) 4 + 3 * scaledTerm (indexBefore u v) (indexAfter u v) 5 + 5 * scaledTerm (indexBefore u v) (indexAfter u v) 6 := by
  simp only [scaledTerm, indexBefore, indexAfter]
  norm_num [Nat.ascFactorial_succ, Nat.ascFactorial_zero, Nat.choose]
  ring_nf
  omega

/-- The two arm comparisons with a growing interval of consecutive chain points.
For N = 204*(1000000+u+v)+r, these arguments are j-1 and N-j. -/
theorem family_shuffle_majorities (u v r : ℕ) (hr : r < 204) :
    bAfter (indexBefore u v) (indexAfter u v+r) < bBefore (indexBefore u v) (indexAfter u v+r) ∧
    aBefore (indexBefore u v) (indexAfter u v+r) < aAfter (indexBefore u v) (indexAfter u v+r) := by
  let i := indexBefore u v
  let l := indexAfter u v
  have am := aMargin u v
  have bm := bMargin u v
  change 2 * scaledTerm i (l + 203) 4 + 10 * scaledTerm i (l + 203) 5 + 10 * scaledTerm i (l + 203) 6 < 10 * scaledTerm i l 0 + 10 * scaledTerm i l 1 + 8 * scaledTerm i l 2 + 4 * scaledTerm i l 3 at am
  change 5 * scaledTerm i (l + 203) 0 + 5 * scaledTerm i (l + 203) 1 + 3 * scaledTerm i (l + 203) 2 + 1 * scaledTerm i (l + 203) 3 < 1 * scaledTerm i l 4 + 3 * scaledTerm i l 5 + 5 * scaledTerm i l 6 at bm
  have s0 := scale_shuffleTerm i (l+r) 0 (by decide)
  have lo0 := scaledTerm_mono i l (l+r) 0 (by omega)
  have hi0 := scaledTerm_mono i (l+r) (l+203) 0 (by omega)
  have s1 := scale_shuffleTerm i (l+r) 1 (by decide)
  have lo1 := scaledTerm_mono i l (l+r) 1 (by omega)
  have hi1 := scaledTerm_mono i (l+r) (l+203) 1 (by omega)
  have s2 := scale_shuffleTerm i (l+r) 2 (by decide)
  have lo2 := scaledTerm_mono i l (l+r) 2 (by omega)
  have hi2 := scaledTerm_mono i (l+r) (l+203) 2 (by omega)
  have s3 := scale_shuffleTerm i (l+r) 3 (by decide)
  have lo3 := scaledTerm_mono i l (l+r) 3 (by omega)
  have hi3 := scaledTerm_mono i (l+r) (l+203) 3 (by omega)
  have s4 := scale_shuffleTerm i (l+r) 4 (by decide)
  have lo4 := scaledTerm_mono i l (l+r) 4 (by omega)
  have hi4 := scaledTerm_mono i (l+r) (l+203) 4 (by omega)
  have s5 := scale_shuffleTerm i (l+r) 5 (by decide)
  have lo5 := scaledTerm_mono i l (l+r) 5 (by omega)
  have hi5 := scaledTerm_mono i (l+r) (l+203) 5 (by omega)
  have s6 := scale_shuffleTerm i (l+r) 6 (by decide)
  have lo6 := scaledTerm_mono i l (l+r) 6 (by omega)
  have hi6 := scaledTerm_mono i (l+r) (l+203) 6 (by omega)
  change bAfter i (l+r) < bBefore i (l+r) ∧ aBefore i (l+r) < aAfter i (l+r)
  unfold aBefore aAfter bBefore bAfter
  omega

/-- A closed directed walk whose vertices before the closing step are distinct. -/
def HasCycle {V : Type*} (edge : V → V → Prop) (k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ w : ℕ → V, w k = w 0 ∧
    (∀ i < k, edge (w i) (w (i+1))) ∧
    (∀ i < k, ∀ j < k, w i = w j → i = j)

/-- In a digraph on two parts, a directed cycle with no consecutive vertices
    in the second part has length at most twice the size of the first part. -/
theorem cycle_length_of_vertex_cover {U W : Type*} [Fintype U] {E : U ⊕ W → U ⊕ W → Prop}
    (cover : ∀ x y, ¬ E (.inr x) (.inr y)) {k : ℕ} (cycle : HasCycle E k) :
    k ≤ Fintype.card U * 2 := by
  classical
  obtain ⟨hk,w,hc,he,hi⟩ := cycle
  let next (i : Fin k) : Fin k := if h : i.val+1 < k then ⟨i.val+1,h⟩ else ⟨0,by omega⟩
  have next_inj : Function.Injective next := by
    intro i j h
    have := congrArg Fin.val h
    apply Fin.ext
    dsimp [next] at this
    split at this <;> split at this <;> simp_all
    omega
  have follow (i : Fin k) : E (w i.val) (w (next i).val) := by
    dsimp [next]
    split
    · exact he i i.isLt
    · have hl : i.val+1 = k := by omega
      simpa [hl, hc] using he i i.isLt
  have lift_inj {i j : Fin k} (h : w i.val = w j.val) : i = j :=
    Fin.ext (hi _ i.isLt _ j.isLt h)
  have exists_charge (i : Fin k) : ∃ p : U × Bool,
      (p.2 = false ∧ w i.val = .inl p.1) ∨
      (p.2 = true ∧ w (next i).val = .inl p.1) := by
    cases h : w i.val with
    | inl u => exact ⟨(u,false),Or.inl ⟨rfl,rfl⟩⟩
    | inr x =>
      cases hn : w (next i).val with
      | inl u => exact ⟨(u,true),Or.inr ⟨rfl,rfl⟩⟩
      | inr y => exact False.elim ((cover x y) (by simpa only [h,hn] using follow i))
  choose charge hcharge using exists_charge
  have hcj : Function.Injective charge := by
    intro i j h
    have ha := hcharge i
    rw [h] at ha
    rcases ha with ⟨b,eqi⟩|⟨b,eqi⟩ <;>
      rcases hcharge j with ⟨b',eqj⟩|⟨b',eqj⟩
    · exact lift_inj (eqi.trans eqj.symm)
    · simp_all
    · simp_all
    · exact next_inj (lift_inj (eqi.trans eqj.symm))
  have hb := Fintype.card_le_of_injective charge hcj
  simpa [Fintype.card_prod] using hb

/-- An increasing band of chain vertices between a reversed pair of arm vertices
    yields every full cycle length from 3 through the band size plus 2. -/
theorem cycle_from_band {U W : Type*} {E : U ⊕ W → U ⊕ W → Prop}
    (a b : U) (hab : a ≠ b) (back : E (.inl a) (.inl b)) {t : ℕ}
    (band : Fin t → W) (hinj : Function.Injective band)
    (start : ∀ j, E (.inl b) (.inr (band j)))
    (stop : ∀ j, E (.inr (band j)) (.inl a))
    (asc : ∀ i j, i < j → E (.inr (band i)) (.inr (band j))) (ht : 0 < t) :
    HasCycle E (t+2) := by
  let walk (i : ℕ) : U ⊕ W :=
    if i = 1 then .inl b else
    if h : 2 ≤ i ∧ i < t+2 then .inr (band ⟨i-2, by omega⟩) else .inl a
  refine ⟨by omega, walk, ?_, ?_, ?_⟩
  · simp [walk, show t+2 ≠ 1 by omega]
  · intro i hi
    by_cases h0 : i = 0
    · subst i; simpa [walk] using back
    by_cases h1 : i = 1
    · subst i
      simpa [walk, show 2 < t+2 by omega] using start ⟨0,ht⟩
    by_cases hlast : i+1 = t+2
    · simpa [walk, h1, show 2 ≤ i by omega, hi, hlast, show t+2 ≠ 1 by omega] using
        stop ⟨i-2,by omega⟩
    · have hp : i+1 < t+2 := by omega
      simpa [walk, h0, h1, show i+1 ≠ 1 by omega, show 2 ≤ i by omega,
        show 2 ≤ i+1 by omega, hi, hp] using
        asc ⟨i-2,by omega⟩ ⟨i+1-2,by omega⟩ (by change i-2 < i+1-2; omega)
  · intro i hi j hj eqv
    dsimp [walk] at eqv
    split at eqv <;> split at eqv
    all_goals repeat' split at eqv
    all_goals simp_all only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
    all_goals first
      | have := congrArg Fin.val (hinj eqv); simp only at this; omega
      | grind

/-- Enumerate shuffles preserving the order within each input word. -/
private def interleaveAux : ℕ → List ℕ → List ℕ → List (List ℕ)
  | 0 => fun l r => if l.isEmpty then [r] else if r.isEmpty then [l] else []
  | n+1 => fun l r =>
    match l,r with
    | [], r => [r]
    | l, [] => [l]
    | u::us, v::vs =>
      ((interleaveAux n us (v::vs)).map (u::·)) ++ ((interleaveAux n (u::us) vs).map (v::·))

def interleave (l r : List ℕ) := interleaveAux (l.length+r.length) l r

abbrev Arm := Fin 12

/-- Arms A and B use labels 0..5 and 6..11, respectively. -/
def armWords (z : Arm) : List (List ℕ) :=
  if z.val < 6 then (interleave [0,1] [2,3,4]).map (· ++ [5])
  else (interleave [7] [8,9,10,11]).map (6::·)

/-- Number of local extensions placing z among the first h vertices. -/
def cum (z : Arm) (h : ℕ) := ((armWords z).filter (fun w => w.idxOf z.val < h)).length

/-- For every local extension, h of its six vertices precede the chain point.
    The shuffle term counts the placements on its two sides. -/
def chainCount (z : Arm) (i l : ℕ) (beforePoint : Bool) :=
  ((List.range 7).map fun h =>
    (if beforePoint then cum z h else (armWords z).length - cum z h) * shuffleTerm i l h).sum

/-- Condition on the local rank of the second mark when mixing different arms. -/
def armCount (u v : Arm) : ℕ :=
  if decide (u.val < 6) == decide (v.val < 6) then
    ((armWords u).filter (fun w => w.idxOf u.val < w.idxOf v.val)).length
  else
    ((armWords v).map fun w =>
      let i := w.idxOf v.val
      chainCount u i (5-i) true).sum

def FamilyFull (n : ℕ) : Arm ⊕ Fin n → Arm ⊕ Fin n → Prop
  | .inl u, .inl v => armCount v u < armCount u v
  | .inl u, .inr j => chainCount u j.val (n-1-j.val) false < chainCount u j.val (n-1-j.val) true
  | .inr j, .inl u => chainCount u j.val (n-1-j.val) true < chainCount u j.val (n-1-j.val) false
  | .inr i, .inr j => i < j

/-- The order of the two arms, expressed as the intersection of their
    increasing words within each component. -/
def armLE (u v : Arm) : Bool :=
  (decide (u.val < 6) == decide (v.val < 6)) && (armWords u).all (fun w => w.idxOf u.val ≤ w.idxOf v.val)

private theorem arm_refl : ∀ u : Arm, armLE u u = true := by decide +kernel
private theorem arm_trans : ∀ u v w : Arm, armLE u v = true → armLE v w = true → armLE u w = true := by
  decide +kernel
private theorem arm_antisymm : ∀ u v : Arm, armLE u v = true → armLE v u = true → u = v := by
  decide +kernel

/-- The chain and the two arms are disjoint order components. -/
def FamilyLE {n : ℕ} : Arm ⊕ Fin n → Arm ⊕ Fin n → Prop
  | .inl u, .inl v => armLE u v = true
  | .inr i, .inr j => i ≤ j
  | _, _ => False

@[instance_reducible] def familyOrder (n : ℕ) : PartialOrder (Arm ⊕ Fin n) where
  le := FamilyLE
  le_refl := by rintro (a|i); exact arm_refl _; exact le_rfl
  le_trans := by rintro (a|i) (b|j) (c|k) <;> simp only [FamilyLE] <;>
                   first | exact arm_trans _ _ _ | exact le_trans | tauto
  le_antisymm := by rintro (a|i) (b|j) <;> simp only [FamilyLE, Sum.inl.injEq, Sum.inr.injEq] <;>
                      first | exact arm_antisymm _ _ | exact le_antisymm | tauto

def FamilyRestricted (n : ℕ) (x y : Arm ⊕ Fin n) : Prop :=
  FamilyFull n x y ∧ match x,y with
    | .inr _, .inr _ => False
    | .inl u, .inl v => 0 < armCount v u
    | _, _ => True

private theorem arm_forced : ∀ u v : Arm, armLE u v = true ↔ armCount v u = 0 := by decide +kernel

theorem family_restricted_is_incomparable (n : ℕ) (u v : Arm ⊕ Fin n) :
    FamilyRestricted n u v ↔ FamilyFull n u v ∧ ¬ FamilyLE u v ∧ ¬ FamilyLE v u := by
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      simp only [FamilyRestricted, FamilyFull, FamilyLE, arm_forced]
      omega
    | inr j => simp [FamilyRestricted, FamilyLE]
  | inr i =>
    cases v with
    | inl b => simp [FamilyRestricted, FamilyLE]
    | inr j => simp [FamilyRestricted, FamilyFull, FamilyLE]; omega

private theorem marked_counts (i l : ℕ) :
    chainCount 1 i l true = aBefore i l ∧ chainCount 1 i l false = aAfter i l ∧
    chainCount 7 i l true = bBefore i l ∧ chainCount 7 i l false = bAfter i l := by
  have ca : [cum 1 0, cum 1 1, cum 1 2, cum 1 3, cum 1 4, cum 1 5, cum 1 6] =
      [0,0,1,3,6,10,10] := by decide
  have cb : [cum 7 0, cum 7 1, cum 7 2, cum 7 3, cum 7 4, cum 7 5, cum 7 6] =
      [0,0,1,2,3,4,5] := by decide
  have wa : (armWords 1).length = 10 := by decide
  have wb : (armWords 7).length = 5 := by decide
  simp only [List.cons.injEq] at ca cb
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,_⟩ := ca
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,_⟩ := cb
  simp [chainCount, show List.range 7 = [0,1,2,3,4,5,6] by decide, wa, wb,
    a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6,aBefore,aAfter,bBefore,bAfter,
    Nat.add_assoc]

private theorem reversed_pair : armCount 7 1 < armCount 1 7 := by decide +kernel

theorem restricted_family_upper (n k : ℕ) (h : HasCycle (FamilyRestricted n) k) : k ≤ 24 := by
  have bound := cycle_length_of_vertex_cover (E := FamilyRestricted n)
    (fun _ _ edge => edge.2) h
  simpa using bound

/-- For n = 204(1,000,000+q)+r the consecutive band has q+1 vertices.
    Its first t vertices produce a full cycle of length t+2. -/
theorem growing_full_spectrum (q r t : ℕ) (hr : r < 204) (ht : 0 < t) (hsize : t ≤ q+1) :
    HasCycle (FamilyFull (204*(1000000+q)+r)) (t+2) := by
  let n := 204*(1000000+q)+r
  let band (j : Fin t) : Fin n := ⟨119000000 + 119*q + j.val, by dsimp [n]; omega⟩
  have hband (j : Fin t) :
      FamilyFull n (.inl 7) (.inr (band j)) ∧ FamilyFull n (.inr (band j)) (.inl 1) := by
    have compare := family_shuffle_majorities (q-j.val) j.val r hr
    have coords : indexBefore (q-j.val) j.val = (band j).val := by dsimp [indexBefore,band]; omega
    have coords' : indexAfter (q-j.val) j.val + r = n-1-(band j).val := by
      dsimp [indexAfter,band,n]; omega
    rw [coords,coords'] at compare
    obtain ⟨ca,ca',cb,cb'⟩ := marked_counts (band j).val (n-1-(band j).val)
    change chainCount 7 _ _ false < chainCount 7 _ _ true ∧ chainCount 1 _ _ true < chainCount 1 _ _ false
    simpa only [cb',cb,ca,ca'] using compare
  apply cycle_from_band (E := FamilyFull n) 1 7 (by decide) reversed_pair band _ (fun i => (hband i).1)
    (fun j => (hband j).2) _ ht
  · intro i j eqv
    apply Fin.ext
    have he := congrArg Fin.val eqv
    dsimp [band] at he
    omega
  · intro i j h
    change (band i).val < (band j).val
    dsimp [band]
    exact Nat.add_lt_add_left h _

/-- Arbitrarily many consecutive full lengths are absent from the restricted
    graph. In particular infinitely many distinct chain sizes answer Question 14. -/
theorem unbounded_missing_lengths (m : ℕ) :
    ∃ n, ∀ d ≤ m, HasCycle (FamilyFull n) (25+d) ∧ ¬ HasCycle (FamilyRestricted n) (25+d) := by
  refine ⟨204*(1000000+(m+22))+0, ?_⟩
  intro d hd
  constructor
  · have h := growing_full_spectrum (m+22) 0 (23+d) (by decide) (by omega) (by omega)
    convert h using 1
    omega
  · intro h
    have := restricted_family_upper _ _ h
    omega

/-- Every sufficiently long chain in this family gives a missing 25-cycle. -/
theorem all_large_chain_lengths (n : ℕ) (hn : 204*1000022 ≤ n) :
    HasCycle (FamilyFull n) 25 ∧ ¬ HasCycle (FamilyRestricted n) 25 := by
  have hr : n % 204 < 204 := Nat.mod_lt _ (by decide)
  have hsize : 23 ≤ (n/204-1000000)+1 := by omega
  have hfull := growing_full_spectrum (n/204-1000000) (n%204) 23 hr (by decide) hsize
  have hn' : 204*(1000000 + (n/204-1000000)) + n%204 = n := by omega
  rw [hn'] at hfull
  refine ⟨hfull, ?_⟩
  intro h
  have := restricted_family_upper _ _ h
  omega

#print axioms all_large_chain_lengths
#print axioms growing_full_spectrum
#print axioms unbounded_missing_lengths


abbrev Vertex := Fin 34

/-- A triple of prefix sizes is indexed by `30 * c + 5 * x + y`. -/
def cLen (s : ℕ) := s / 30
def xLen (s : ℕ) := s / 5 % 6
def yLen (s : ℕ) := s % 5

/-- The nine implications express the cross-chain prerequisites. -/
def legal (s : ℕ) : Bool :=
  (cLen s < 8 || 2 ≤ yLen s) && (cLen s < 17 || 1 ≤ xLen s) &&
  (cLen s < 21 || 3 ≤ xLen s) && (cLen s < 22 || 5 ≤ xLen s) &&
  (xLen s < 3 || 20 ≤ cLen s) && (yLen s < 1 || 1 ≤ cLen s) &&
  (yLen s < 2 || 5 ≤ cLen s) && (yLen s < 3 || 6 ≤ cLen s) &&
  (yLen s < 4 || 8 ≤ cLen s)

/-- Number of paths from the empty prefix. Each term deletes its last point. -/
def prefixPaths (s : ℕ) : ℕ :=
  if legal s then
    (if s = 0 then 1 else 0) +
    (if hc : 0 < cLen s then prefixPaths (s - 30) else 0) +
    (if hx : 0 < xLen s then prefixPaths (s - 5) else 0) +
    (if hy : 0 < yLen s then prefixPaths (s - 1) else 0)
  else 0
termination_by s
decreasing_by all_goals (simp_all [cLen, xLen, yLen]; omega)

/-- Number of paths to the full prefix. Each term adds its first point. -/
def suffix (s : ℕ) : ℕ :=
  if _hs : s < 779 then
    if legal s then
      (if cLen s < 25 then suffix (s + 30) else 0) +
      (if xLen s < 5 then suffix (s + 5) else 0) +
      (if yLen s < 4 then suffix (s + 1) else 0)
    else 0
  else if s = 779 then 1 else 0
termination_by 779 - s
decreasing_by all_goals omega

/-- The integer tables below certify both recurrences at every state. -/
private def prefixes : List (List ℕ) := [
  [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 2, 3, 0, 0, 0, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 2, 0, 0, 0, 3, 8, 0, 0, 0, 6, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 3, 0, 0, 0, 4, 15, 0, 0, 0, 10, 45, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 4, 0, 0, 0, 5, 24, 0, 0, 0, 15, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 5, 5, 0, 0, 6, 35, 40, 0, 0, 21, 140, 180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 6, 11, 11, 0, 7, 48, 99, 110, 0, 28, 216, 495, 605, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 7, 18, 29, 0, 8, 63, 180, 319, 0, 36, 315, 990, 1914, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 18, 47, 47, 0, 0, 198, 564, 611, 0, 0, 1188, 3666, 4277, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 18, 65, 112, 0, 0, 216, 845, 1568, 0, 0, 1404, 5915, 11760, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 18, 83, 195, 0, 0, 234, 1162, 2925, 0, 0, 1638, 8715, 23400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 18, 101, 296, 0, 0, 252, 1515, 4736, 0, 0, 1890, 12120, 40256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 18, 119, 415, 0, 0, 270, 1904, 7055, 0, 0, 2160, 16184, 63495, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 18, 137, 552, 0, 0, 288, 2329, 9936, 0, 0, 2448, 20961, 94392, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 18, 155, 707, 0, 0, 306, 2790, 13433, 0, 0, 2754, 26505, 134330, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 18, 173, 880, 0, 0, 324, 3287, 17600, 0, 0, 3078, 32870, 184800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 18, 191, 1071, 0, 0, 342, 3820, 22491, 0, 0, 3420, 40110, 247401, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 342, 4162, 26653, 0, 0, 3762, 48034, 322088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 342, 4504, 31157, 0, 0, 4104, 56642, 409887, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 342, 4846, 36003, 0, 0, 4446, 65934, 511824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 342, 5188, 41191, 0, 0, 4788, 75910, 628925, 0, 0, 4788, 80698, 709623, 0, 0, 4788, 85486, 795109, 0, 0, 4788, 90274, 885383],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4788, 85486, 795109, 0, 0, 9576, 180548, 1770766, 0, 0, 14364, 285186, 2941335],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14364, 299550, 3240885],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14364, 313914, 3554799],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14364, 328278, 3883077],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14364, 342642, 4225719]]
private def suffixes : List (List ℕ) := [
  [4225719, 0, 0, 0, 0, 347325, 0, 0, 0, 0, 14301, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [3878394, 593586, 0, 0, 0, 333024, 53358, 0, 0, 0, 14301, 2394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2951784, 540228, 0, 0, 0, 265365, 50964, 0, 0, 0, 11907, 2394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2146191, 489264, 0, 0, 0, 202494, 48570, 0, 0, 0, 9513, 2394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1454433, 440694, 0, 0, 0, 144411, 46176, 0, 0, 0, 7119, 2394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [869328, 394518, 120129, 0, 0, 91116, 43782, 14166, 0, 0, 4725, 2394, 819, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [383694, 230607, 105963, 7494, 0, 42609, 27222, 13347, 984, 0, 2331, 1575, 819, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [110478, 97422, 85122, 6510, 0, 13056, 12300, 11544, 921, 0, 756, 756, 756, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 67068, 5589, 243, 0, 0, 9867, 858, 39, 0, 0, 693, 63, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 51612, 4488, 204, 0, 0, 8316, 756, 36, 0, 0, 630, 60, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 38808, 3528, 168, 0, 0, 6930, 660, 33, 0, 0, 570, 57, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 28350, 2700, 135, 0, 0, 5700, 570, 30, 0, 0, 513, 54, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 19950, 1995, 105, 0, 0, 4617, 486, 27, 0, 0, 459, 51, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 13338, 1404, 78, 0, 0, 3672, 408, 24, 0, 0, 408, 48, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 8262, 918, 54, 0, 0, 2856, 336, 21, 0, 0, 360, 45, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 4488, 528, 33, 0, 0, 2160, 270, 18, 0, 0, 315, 42, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1800, 225, 15, 0, 0, 1575, 210, 15, 0, 0, 273, 39, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1092, 156, 12, 0, 0, 234, 36, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 702, 108, 9, 0, 0, 198, 33, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 396, 66, 6, 0, 0, 165, 30, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 165, 30, 3, 0, 0, 135, 27, 3, 0, 0, 108, 24, 3, 0, 0, 56, 14, 2, 0, 0, 21, 6, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 7, 1, 0, 0, 21, 6, 1, 0, 0, 15, 5, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 4, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 3, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]]
private def pre (s : ℕ) : ℕ := (prefixes.getD (s/30) []).getD (s%30) 0
private def post (s : ℕ) : ℕ := (suffixes.getD (s/30) []).getD (s%30) 0

private theorem on_grid (P : ℕ → Prop)
    (h : ∀ (c : Fin 26) (t : Fin 30), P (30*c.val+t.val)) (s : ℕ) (hs : s < 780) : P s := by
  have h' := h ⟨s/30,by omega⟩ ⟨s%30,by omega⟩
  simpa only [Fin.val_mk, Nat.div_add_mod] using h'

private def preRhs (s : ℕ) : ℕ :=
    if legal s then (if s = 0 then 1 else 0) +
      (if 0 < cLen s then pre (s-30) else 0) +
      (if 0 < xLen s then pre (s-5) else 0) +
      (if 0 < yLen s then pre (s-1) else 0) else 0

private def postRhs (s : ℕ) : ℕ :=
    if s < 779 then if legal s then
      (if cLen s < 25 then post (s+30) else 0) +
      (if xLen s < 5 then post (s+5) else 0) +
      (if yLen s < 4 then post (s+1) else 0) else 0
      else if s = 779 then 1 else 0

private theorem prefix_table (s : ℕ) (hs : s < 780) : pre s = preRhs s :=
  on_grid (fun j => pre j = preRhs j) (by
    intro c
    fin_cases c <;> decide +kernel) s hs

private theorem suffix_table (s : ℕ) (hs : s < 780) : post s = postRhs s :=
  on_grid (fun j => post j = postRhs j) (by
    intro c
    fin_cases c <;> decide +kernel) s hs

theorem pre_correct (s : ℕ) (hs : s < 780) : pre s = prefixPaths s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rw [prefixPaths.eq_1, prefix_table s hs, preRhs]
    by_cases hc : 0 < cLen s <;> by_cases hx : 0 < xLen s <;> by_cases hy : 0 < yLen s <;>
      simp only [hc, hx, hy, ↓reduceDIte, ↓reduceIte] <;>
      (try rw [ih (s-30) (by unfold cLen at *; omega) (by omega)]) <;>
      (try rw [ih (s-5) (by unfold xLen at *; omega) (by omega)]) <;>
      rw [ih (s-1) (by unfold yLen at *; omega) (by omega)]

theorem post_correct (s : ℕ) (hs : s < 780) : post s = suffix s := by
  rw [suffix.eq_1, suffix_table s hs, postRhs]
  by_cases h : s < 779
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    by_cases hc : cLen s < 25 <;> by_cases hx : xLen s < 5 <;> by_cases hy : yLen s < 4 <;>
      simp only [hc, hx, hy, ↓reduceIte] <;>
      (try rw [post_correct (s+30) (by unfold cLen at *; omega)]) <;>
      (try rw [post_correct (s+5) (by unfold xLen at *; omega)]) <;>
      rw [post_correct (s+1) (by omega)]
  · simp [h]
termination_by 779 - s
decreasing_by all_goals omega

theorem total_extensions : prefixPaths 779 = 4225719 := by
  rw [← pre_correct 779 (by decide)]
  decide

/-- Does the prefix already contain the given vertex? Labels are zero-based. -/
def contains (s : ℕ) (v : Vertex) : Bool :=
  if v.val < 25 then v.val < cLen s else
  if v.val < 30 then v.val - 25 < xLen s else v.val - 30 < yLen s

/-- All possible prefixes immediately before adding the specified vertex.
    The other two coordinates vary independently over their ranges. -/
def cuts (v : Vertex) : List (ℕ × ℕ) :=
  if v.val < 25 then (List.range 30).map fun i => (v.val*30+i, 30)
  else if v.val < 30 then (List.range 130).map fun i => (i/5*30+(v.val-25)*5+i%5, 5)
  else (List.range 156).map fun i => (i/6*30+i%6*5+(v.val-30), 1)

/-- Partition the extensions with `u` before `v` at the unique step adding `u`. -/
def before (u v : Vertex) : ℕ :=
  ((cuts u).map fun (s,d) => if contains (s+d) v then 0 else prefixPaths s * suffix (s+d)).sum

private def fastBefore (u v : Vertex) : ℕ :=
  ((cuts u).map fun (s,d) => if contains (s+d) v then 0 else pre s * post (s+d)).sum

private theorem cuts_bounded (u : Vertex) : ∀ p ∈ cuts u, p.1 < 780 ∧ p.1+p.2 < 780 := by
  unfold cuts
  split <;> (try split) <;> intro p hp <;> simp only [List.mem_map, List.mem_range] at hp <;>
    obtain ⟨i, hi, rfl⟩ := hp <;> simp <;> omega

private theorem before_correct (u v : Vertex) : fastBefore u v = before u v := by
  unfold fastBefore before
  congr 1
  apply List.map_congr_left
  rintro ⟨s,d⟩ hp
  obtain ⟨h₁,h₂⟩ := cuts_bounded u (s,d) hp
  simp only [pre_correct s h₁, post_correct (s+d) h₂]

def Full (u v : Vertex) : Prop := prefixPaths 779 < 2 * before u v
def Restricted (u v : Vertex) : Prop := Full u v ∧ 0 < before v u

/-- Three disjoint move tags encode a saturated path in the three-chain prefix grid. -/
abbrev ChainWord := List ℕ

private def taggedWords (step : ℕ) (ws : List ChainWord) : List ChainWord :=
  ws.map (List.cons step)

private def pathBranches (seed : Bool) (c x y : List ChainWord) : List ChainWord :=
  (if seed then [[]] else []) ++ taggedWords 30 c ++ taggedWords 5 x ++ taggedWords 1 y

private theorem length_pathBranches (seed : Bool) (c x y : List ChainWord) :
    (pathBranches seed c x y).length =
      (if seed then 1 else 0) + c.length + x.length + y.length := by
  cases seed <;> simp [pathBranches, taggedWords, Nat.add_assoc]
  omega

/-- Prefixes are stored backwards so that deletion of the final move removes the head. -/
def prefixWords (s : ℕ) : List ChainWord :=
  if legal s then pathBranches (decide (s=0))
    (if hc : 0 < cLen s then prefixWords (s-30) else [])
    (if hx : 0 < xLen s then prefixWords (s-5) else [])
    (if hy : 0 < yLen s then prefixWords (s-1) else [])
  else []
termination_by s
decreasing_by all_goals (simp_all [cLen, xLen, yLen]; omega)

/-- Each suffix is stored in forward order, beginning with its next move. -/
def suffixWords (s : ℕ) : List ChainWord :=
  if _hs : s<779 then
    if legal s then pathBranches false
      (if cLen s<25 then suffixWords (s+30) else [])
      (if xLen s<5 then suffixWords (s+5) else [])
      (if yLen s<4 then suffixWords (s+1) else [])
    else []
  else if s=779 then [[]] else []
termination_by 779-s
decreasing_by all_goals omega

theorem prefixWords_length (s : ℕ) : (prefixWords s).length = prefixPaths s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rw [prefixWords.eq_1, prefixPaths.eq_1]
    have hc (h : 0<cLen s) := ih (s-30) (by unfold cLen at h; omega)
    have hx (h : 0<xLen s) := ih (s-5) (by unfold xLen at h; omega)
    have hy (h : 0<yLen s) := ih (s-1) (by unfold yLen at h; omega)
    by_cases h : legal s = true
    · simp only [h, ↓reduceIte, length_pathBranches]
      by_cases a : 0<cLen s <;> by_cases b : 0<xLen s <;> by_cases c : 0<yLen s <;>
        simp [a,b,c,hc,hx,hy]
    · simp [h]

theorem suffixWords_length (s : ℕ) : (suffixWords s).length = suffix s := by
  rw [suffixWords.eq_1, suffix.eq_1]
  by_cases h : s<779
  · have hc := suffixWords_length (s+30)
    have hx := suffixWords_length (s+5)
    have hy := suffixWords_length (s+1)
    by_cases hl : legal s = true
    · simp only [h, hl, ↓reduceIte, ↓reduceDIte, length_pathBranches]
      by_cases a : cLen s<25 <;> by_cases b : xLen s<5 <;> by_cases c : yLen s<4 <;>
        simp [a,b,c,hc,hx,hy]
    · simp [h,hl]
  · by_cases hz : s=779 <;> simp [h,hz]
termination_by 779-s
decreasing_by all_goals omega

/-- Combine a reversed prefix, the unique distinguished move, and a forward suffix. -/
private def joinWords (step : ℕ) (ls rs : List ChainWord) : List ChainWord :=
  ls.flatMap fun l => rs.map fun r => l.reverse ++ step :: r

private theorem length_joinWords (step : ℕ) (ls rs : List ChainWord) :
    (joinWords step ls rs).length = ls.length * rs.length := by
  induction ls with
  | nil => simp [joinWords]
  | cons l ls ih =>
    change ((rs.map fun r => l.reverse ++ step :: r) ++ joinWords step ls rs).length = _
    simp [ih, Nat.succ_mul, Nat.add_comm]

/-- Full words partitioned at the step adding u, while v is still absent. -/
def beforeWords (u v : Vertex) : List ChainWord :=
  (cuts u).flatMap fun (s,d) => if contains (s+d) v then [] else
    joinWords d (prefixWords s) (suffixWords (s+d))

theorem beforeWords_length (u v : Vertex) : (beforeWords u v).length = before u v := by
  unfold beforeWords before
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  rintro ⟨s,d⟩ _
  by_cases h : contains (s+d) v = true <;>
    simp [h, length_joinWords, prefixWords_length, suffixWords_length]

theorem full_iff_path_majority (u v : Vertex) :
    Full u v ↔ (prefixWords 779).length < 2 * (beforeWords u v).length := by
  simp only [Full, prefixWords_length, beforeWords_length]

#print axioms full_iff_path_majority

private def rankTable : List ℕ := [0, 1, 2, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 15, 19, 20, 21, 22, 23, 24, 28, 30, 31, 32, 33, 6, 15, 25, 27, 29, 3, 8, 15, 26]
def rank (u : Vertex) : ℕ := rankTable.getD u.val 0


/-- Suppress zero-weight cuts once per vertex, before checking its 34 entries. -/
private def toWeight (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let weight := pre p.1 * post (p.1+p.2)
  if weight = 0 then none else some (p.1+p.2,weight)

private def contribution (v : Vertex) (p : ℕ × ℕ) : ℕ := if contains p.1 v then 0 else p.2

private def weightTable : List (List (ℕ × ℕ)) := [
  [(30,3878394), (35,333024), (40,14301)],
  [(60,2951784), (61,540228), (65,530730), (66,152892), (70,35721), (71,14364)],
  [(90,2146191), (91,978528), (95,607482), (96,388560), (100,57078), (101,47880)],
  [(120,1454433), (121,1322082), (125,577644), (126,692640), (130,71190), (131,107730)],
  [(150,869328), (151,1578072), (155,455580), (156,1050768), (160,70875), (161,201096)],
  [(180,383694), (181,1153035), (182,529815), (185,255654), (186,952770), (187,533880), (190,48951), (191,220500), (192,147420)],
  [(210,110478), (211,584532), (212,936342), (213,71610), (215,91392), (216,590400), (217,1142856), (218,101310), (220,21168), (221,163296), (222,374220), (223,38115)],
  [(242,1207224), (243,162081), (247,1776060), (248,273702), (252,686070), (253,120582)],
  [(272,929016), (273,210936), (274,9588), (277,1646568), (278,426384), (279,21996), (282,748440), (283,219960), (284,12831)],
  [(302,698544), (303,229320), (304,18816), (307,1496880), (308,557700), (309,51744), (312,800280), (313,337155), (314,35280)],
  [(332,510300), (333,224100), (334,26325), (337,1333800), (338,662340), (339,87750), (342,840294), (343,470610), (344,70200)],
  [(362,359100), (363,201495), (364,31080), (367,1163484), (368,736290), (369,127872), (372,867510), (373,618120), (374,120768)],
  [(392,240084), (393,167076), (394,32370), (397,991440), (398,776832), (399,169320), (402,881280), (403,776832), (404,190485)],
  [(422,148716), (423,125766), (424,29808), (427,822528), (428,782544), (429,208656), (432,881280), (433,943245), (434,283176)],
  [(452,80784), (453,81840), (454,23331), (457,660960), (458,753300), (459,241794), (462,867510), (463,1113210), (464,402990)],
  [(482,32400), (483,38925), (484,13200), (487,510300), (488,690270), (489,264000), (492,840294), (493,1281930), (494,554400)],
  [(517,373464), (518,595920), (519,269892), (522,800280), (523,1443960), (524,742203)],
  [(547,240084), (548,449496), (549,239877), (552,744876), (553,1585122), (554,966264)],
  [(577,135432), (578,297264), (579,186942), (582,677160), (583,1699260), (584,1229661)],
  [(607,56430), (608,145380), (609,108009), (612,600210), (613,1780218), (614,1535472)],
  [(647,134064), (648,564886), (649,709623), (652,100548), (653,512916), (654,795109), (657,71820), (658,451370), (659,885383)],
  [(687,143640), (688,1140744), (689,2941335)],
  [(717,86184), (718,898650), (719,3240885)],
  [(747,43092), (748,627828), (749,3554799)],
  [(777,14364), (778,328278), (779,3883077)],
  [(5,347325), (35,333024), (36,53358), (65,265365), (66,101928), (95,202494), (96,145710), (125,144411), (126,184704), (155,91116), (156,218910), (157,70830), (185,42609), (186,163332), (187,146817), (188,10824), (215,13056), (216,86100), (217,207792), (218,26709), (247,177606), (248,40326), (249,1833), (277,149688), (278,49140), (279,4032), (307,124740), (308,54780), (309,6435), (337,102600), (338,57570), (339,8880), (367,83106), (368,57834), (369,11205), (397,66096), (398,55896), (399,13248), (427,51408), (428,52080), (429,14847), (457,38880), (458,46710), (459,15840), (487,28350), (488,40110), (489,16065)],
  [(10,14301), (40,28602), (41,7182), (70,35721), (71,19152), (100,38052), (101,35910), (130,35595), (131,57456), (160,28350), (161,83790), (162,32760), (190,16317), (191,75600), (192,81081), (193,6930), (220,6048), (221,47628), (222,136080), (223,20097), (252,137214), (253,35532), (254,1833), (282,136080), (283,50700), (284,4704), (312,133380), (313,66234), (314,8775), (342,129276), (343,81810), (344,14208), (372,123930), (373,97104), (374,21165), (402,117504), (403,111792), (404,29808), (432,110160), (433,125550), (434,40299), (462,102060), (463,138054), (464,52800), (492,93366), (493,148980), (494,67473), (522,80028), (523,149832), (524,79959), (552,67716), (553,148632), (554,93471), (582,56430), (583,145380), (584,108009), (612,46170), (613,140076), (614,123573)],
  [(617,517104), (618,1821840), (619,1886775)],
  [(622,268128), (623,1129772), (624,1419246), (652,100548), (653,512916), (654,795109)],
  [(627,100548), (628,512916), (629,795109), (657,143640), (658,902740), (659,1770766)],
  [(31,593586), (36,106716), (41,7182), (61,540228), (66,152892), (71,14364), (91,489264), (96,194280), (101,23940), (121,440694), (126,230880), (131,35910), (151,394518), (156,262692), (161,50274), (181,230607), (186,190554), (191,44100), (211,97422), (216,98400), (221,27216)],
  [(152,600645), (157,495810), (162,114660), (182,635778), (187,640656), (192,176904), (212,595854), (217,727272), (222,238140)],
  [(183,82434), (188,97416), (193,31185), (213,117180), (218,165780), (223,62370), (243,100602), (248,169884), (253,74844), (273,80784), (278,163296), (283,84240), (303,63504), (308,154440), (313,93366), (333,48600), (338,143640), (343,102060), (363,35910), (368,131220), (373,110160), (393,25272), (398,117504), (403,117504), (423,16524), (428,102816), (433,123930), (453,9504), (458,87480), (463,129276), (483,4050), (488,71820), (493,133380), (518,53352), (523,135432), (548,36936), (553,135432), (578,22572), (583,133380), (608,10260), (613,129276), (618,114912), (623,67032), (628,28728), (648,33516), (653,57456), (658,71820), (688,57456), (718,43092), (748,28728), (778,14364)],
  [(244,11421), (249,21996), (254,10998), (274,13260), (279,30420), (284,17745), (304,13944), (309,38346), (314,26145), (334,13635), (339,45450), (344,36360), (364,12495), (369,51408), (374,48552), (394,10686), (399,55896), (404,62883), (424,8370), (429,58590), (434,79515), (454,5709), (459,59166), (464,98610), (484,2865), (489,57300), (494,120330), (519,49944), (524,144102), (549,40536), (554,169926), (579,29076), (584,197802), (609,15564), (614,227730), (619,242094), (624,170972), (629,90274), (649,85486), (654,180548), (659,285186), (689,299550), (719,313914), (749,328278), (779,342642)]]

private def weights (u : Vertex) := weightTable.getD u.val []
private theorem weights_correct : ∀ u : Vertex, weights u = (cuts u).filterMap toWeight := by
  intro u
  fin_cases u <;> decide +kernel

private theorem weight_sum (v : Vertex) (l : List (ℕ × ℕ)) :
    ((l.filterMap toWeight).map (contribution v)).sum =
    (l.map (fun (s,d) => if contains (s+d) v then 0 else pre s * post (s+d))).sum := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨s,d⟩ := p
    by_cases h : pre s * post (s+d) = 0
    · simp [toWeight, h, ih]
    · simp [toWeight, h, contribution, ih]

private def fromWeights (u v : Vertex) := ((weights u).map (contribution v)).sum

private theorem fromWeights_correct (u v : Vertex) : fromWeights u v = before u v := by
  unfold fromWeights
  rw [weights_correct, weight_sum]
  exact before_correct u v

/-- The exact orientation counts are checked by cutting the extension at its
    unique occurrence of the first vertex. One row is certified at a time. -/
private def counts : List (List ℕ) := [
  [0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 3878394, 4211418, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719],
  [0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 3492012, 4175634, 4225719, 4225719, 4225719, 3518235, 4225719, 4225719, 4225719],
  [0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 3124719, 4120761, 4225719, 4225719, 4225719, 2810751, 4225719, 4225719, 4225719],
  [0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 2776515, 4046799, 4225719, 4225719, 4225719, 2103267, 4225719, 4225719, 4225719],
  [0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 2447400, 3953748, 4225719, 4225719, 4225719, 1395783, 4225719, 4225719, 4225719],
  [0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 2066544, 3808848, 4225719, 4225719, 4225719, 688299, 3014604, 4225719, 4225719],
  [0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 1702962, 3628920, 4225719, 4225719, 4225719, 223038, 1561266, 4014684, 4225719],
  [0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 1369305, 3419067, 4225719, 4225719, 4225719, 0, 0, 3669354, 4225719],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 1149540, 3244488, 4225719, 4225719, 4225719, 0, 0, 3324024, 4181304],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 946680, 3053004, 4225719, 4225719, 4225719, 0, 0, 2995704, 4119879],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 760725, 2844615, 4225719, 4225719, 4225719, 0, 0, 2684394, 4041444],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 591675, 2619321, 4225719, 4225719, 4225719, 0, 0, 2390094, 3945999],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 439530, 2377122, 4225719, 4225719, 4225719, 0, 0, 2112804, 3833544],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 304290, 2118018, 4225719, 4225719, 4225719, 0, 0, 1852524, 3704079],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 185955, 1842009, 4225719, 4225719, 4225719, 0, 0, 1609254, 3557604],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 84525, 1549095, 4225719, 4225719, 4225719, 0, 0, 1382994, 3394119],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 0, 1239276, 4225719, 4225719, 4225719, 0, 0, 1173744, 3213624],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 0, 929457, 4225719, 4225719, 4225719, 0, 0, 984960, 3019578],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 0, 619638, 4225719, 4225719, 4225719, 0, 0, 812592, 2809116],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 0, 309819, 4225719, 4225719, 4225719, 0, 0, 656640, 2582238],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 0, 0, 0, 1408573, 2817146, 0, 0, 306432, 1835604],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 0, 0, 0, 0, 0, 0, 0, 143640, 1284384],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 0, 0, 0, 0, 0, 0, 0, 86184, 984834],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 0, 0, 0, 0, 0, 0, 0, 43092, 670920],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14364, 342642],
  [347325, 733707, 1101000, 1449204, 1778319, 2159175, 2522757, 2856414, 3076179, 3279039, 3464994, 3634044, 3786189, 3921429, 4039764, 4141194, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 0, 4225719, 4225719, 4225719, 4225719, 1439400, 2393442, 3641355, 4133334],
  [14301, 50085, 104958, 178920, 271971, 416871, 596799, 806652, 981231, 1172715, 1381104, 1606398, 1848597, 2107701, 2383710, 2676624, 2986443, 3296262, 3606081, 3915900, 4225719, 4225719, 4225719, 4225719, 4225719, 0, 0, 4225719, 4225719, 4225719, 202986, 529704, 2112939, 3579642],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4225719, 4225719, 4225719, 4225719, 4225719, 0, 0, 0, 4225719, 4225719, 0, 0, 517104, 2338944],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2817146, 4225719, 4225719, 4225719, 4225719, 0, 0, 0, 0, 4225719, 0, 0, 368676, 2011364],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1408573, 4225719, 4225719, 4225719, 4225719, 0, 0, 0, 0, 0, 0, 0, 244188, 1659844],
  [0, 707484, 1414968, 2122452, 2829936, 3537420, 4002681, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 2786319, 4022733, 4225719, 4225719, 4225719, 0, 4225719, 4225719, 4225719],
  [0, 0, 0, 0, 0, 1211115, 2664453, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 4225719, 1832277, 3696015, 4225719, 4225719, 4225719, 0, 0, 4225719, 4225719],
  [0, 0, 0, 0, 0, 0, 211035, 556365, 901695, 1230015, 1541325, 1835625, 2112915, 2373195, 2616465, 2842725, 3051975, 3240759, 3413127, 3569079, 3919287, 4082079, 4139535, 4182627, 4211355, 584364, 2112780, 3708615, 3857043, 3981531, 0, 0, 0, 4225719],
  [0, 0, 0, 0, 0, 0, 0, 0, 44415, 105840, 184275, 279720, 392175, 521640, 668115, 831600, 1012095, 1206141, 1416603, 1643481, 2390115, 2941335, 3240885, 3554799, 3883077, 92385, 646077, 1886775, 2214355, 2565875, 0, 0, 0, 0]]
private def counted (u v : Vertex) := (counts.getD u.val []).getD v.val 0
private theorem row0 : ∀ v : Vertex, counted 0 v = fromWeights 0 v := by decide +kernel
private theorem row1 : ∀ v : Vertex, counted 1 v = fromWeights 1 v := by decide +kernel
private theorem row2 : ∀ v : Vertex, counted 2 v = fromWeights 2 v := by decide +kernel
private theorem row3 : ∀ v : Vertex, counted 3 v = fromWeights 3 v := by decide +kernel
private theorem row4 : ∀ v : Vertex, counted 4 v = fromWeights 4 v := by decide +kernel
private theorem row5 : ∀ v : Vertex, counted 5 v = fromWeights 5 v := by decide +kernel
private theorem row6 : ∀ v : Vertex, counted 6 v = fromWeights 6 v := by decide +kernel
private theorem row7 : ∀ v : Vertex, counted 7 v = fromWeights 7 v := by decide +kernel
private theorem row8 : ∀ v : Vertex, counted 8 v = fromWeights 8 v := by decide +kernel
private theorem row9 : ∀ v : Vertex, counted 9 v = fromWeights 9 v := by decide +kernel
private theorem row10 : ∀ v : Vertex, counted 10 v = fromWeights 10 v := by decide +kernel
private theorem row11 : ∀ v : Vertex, counted 11 v = fromWeights 11 v := by decide +kernel
private theorem row12 : ∀ v : Vertex, counted 12 v = fromWeights 12 v := by decide +kernel
private theorem row13 : ∀ v : Vertex, counted 13 v = fromWeights 13 v := by decide +kernel
private theorem row14 : ∀ v : Vertex, counted 14 v = fromWeights 14 v := by decide +kernel
private theorem row15 : ∀ v : Vertex, counted 15 v = fromWeights 15 v := by decide +kernel
private theorem row16 : ∀ v : Vertex, counted 16 v = fromWeights 16 v := by decide +kernel
private theorem row17 : ∀ v : Vertex, counted 17 v = fromWeights 17 v := by decide +kernel
private theorem row18 : ∀ v : Vertex, counted 18 v = fromWeights 18 v := by decide +kernel
private theorem row19 : ∀ v : Vertex, counted 19 v = fromWeights 19 v := by decide +kernel
private theorem row20 : ∀ v : Vertex, counted 20 v = fromWeights 20 v := by decide +kernel
private theorem row21 : ∀ v : Vertex, counted 21 v = fromWeights 21 v := by decide +kernel
private theorem row22 : ∀ v : Vertex, counted 22 v = fromWeights 22 v := by decide +kernel
private theorem row23 : ∀ v : Vertex, counted 23 v = fromWeights 23 v := by decide +kernel
private theorem row24 : ∀ v : Vertex, counted 24 v = fromWeights 24 v := by decide +kernel
private theorem row25 : ∀ v : Vertex, counted 25 v = fromWeights 25 v := by decide +kernel
private theorem row26 : ∀ v : Vertex, counted 26 v = fromWeights 26 v := by decide +kernel
private theorem row27 : ∀ v : Vertex, counted 27 v = fromWeights 27 v := by decide +kernel
private theorem row28 : ∀ v : Vertex, counted 28 v = fromWeights 28 v := by decide +kernel
private theorem row29 : ∀ v : Vertex, counted 29 v = fromWeights 29 v := by decide +kernel
private theorem row30 : ∀ v : Vertex, counted 30 v = fromWeights 30 v := by decide +kernel
private theorem row31 : ∀ v : Vertex, counted 31 v = fromWeights 31 v := by decide +kernel
private theorem row32 : ∀ v : Vertex, counted 32 v = fromWeights 32 v := by decide +kernel
private theorem row33 : ∀ v : Vertex, counted 33 v = fromWeights 33 v := by decide +kernel

private theorem count_correct (u v : Vertex) : counted u v = before u v := by
  trans fromWeights u v
  · fin_cases u
    · exact row0 v
    · exact row1 v
    · exact row2 v
    · exact row3 v
    · exact row4 v
    · exact row5 v
    · exact row6 v
    · exact row7 v
    · exact row8 v
    · exact row9 v
    · exact row10 v
    · exact row11 v
    · exact row12 v
    · exact row13 v
    · exact row14 v
    · exact row15 v
    · exact row16 v
    · exact row17 v
    · exact row18 v
    · exact row19 v
    · exact row20 v
    · exact row21 v
    · exact row22 v
    · exact row23 v
    · exact row24 v
    · exact row25 v
    · exact row26 v
    · exact row27 v
    · exact row28 v
    · exact row29 v
    · exact row30 v
    · exact row31 v
    · exact row32 v
    · exact row33 v
  · exact fromWeights_correct u v

theorem witness_counts :
    before 12 13 = 4225719 ∧ before 13 26 = 2118018 ∧
    before 26 32 = 2112939 ∧ before 32 12 = 2112915 := by
  simp only [← count_correct]
  decide +kernel

#print axioms witness_counts

private def fullB (u v : Vertex) : Bool := 4225719 < 2 * counted u v
private def restrictedB (u v : Vertex) : Bool := fullB u v && 0 < counted v u
private theorem full_iff (u v) : Full u v ↔ fullB u v = true := by
  simp [Full, fullB, total_extensions, count_correct]
private theorem restricted_iff (u v) : Restricted u v ↔ restrictedB u v = true := by
  simp [Restricted, full_iff, restrictedB, count_correct]

/-- The principal order ideal of each vertex, encoded as a prefix triple. -/
private def principalTable : List ℕ := [30, 60, 90, 120, 150, 180, 210, 242, 272, 302, 332, 362, 392, 422, 452, 482, 517, 547, 577, 607, 647, 687, 717, 747, 777, 5, 10, 617, 622, 627, 31, 152, 183, 244]
def principal (v : Vertex) : ℕ := principalTable.getD v.val 0
def WitnessLE (u v : Vertex) : Prop := contains (principal v) u = true

private def idealRequirement (v : Vertex) (s : ℕ) : Prop :=
    legal s = true → contains s v = true →
    cLen (principal v) ≤ cLen s ∧ xLen (principal v) ≤ xLen s ∧ yLen (principal v) ≤ yLen s

/-- For each vertex the nine prerequisites imply its three principal-ideal
    bounds. The same finite grid also supplies a direct decision procedure. -/
private theorem ideal_grid : ∀ (v : Vertex) (c : Fin 26) (t : Fin 30),
    idealRequirement v (30*c.val+t.val) := by
  intro v
  fin_cases v
  all_goals first
    | intro c t
      generalize 30*c.val+t.val = s
      unfold idealRequirement
      intro hl hv
      simp [legal] at hl
      norm_num [contains] at hv
      generalize cLen s = nc at *
      generalize xLen s = nx at *
      generalize yLen s = ny at *
      norm_num [principal, principalTable, List.getD, cLen, xLen, yLen]
      omega
    | unfold idealRequirement
      intro c
      fin_cases c <;> decide +kernel

private theorem ideal_minimal (v : Vertex) (s : Fin 780) : idealRequirement v s :=
  on_grid _ (ideal_grid v) s s.isLt

private theorem ideal_valid : ∀ v : Vertex,
    principal v < 780 ∧ legal (principal v) = true ∧ contains (principal v) v = true := by
  decide +kernel

/-- A comparison holds exactly when it is respected by all admissible ideals. -/
theorem witness_le_iff (u v : Vertex) : WitnessLE u v ↔
    ∀ s : Fin 780, legal s = true → contains s v = true → contains s u = true := by
  constructor
  · intro h s hs hv
    obtain ⟨hc,hx,hy⟩ := ideal_minimal v s hs hv
    unfold WitnessLE at h
    by_cases hC : u.val < 25
    · have hu : u.val < cLen (principal v) := by simpa [contains,hC] using h
      simpa [contains,hC] using lt_of_lt_of_le hu hc
    · by_cases hX : u.val < 30
      · have hu : u.val-25 < xLen (principal v) := by simpa [contains,hC,hX] using h
        simpa [contains,hC,hX] using lt_of_lt_of_le hu hx
      · have hu : u.val-30 < yLen (principal v) := by simpa [contains,hC,hX] using h
        simpa [contains,hC,hX] using lt_of_lt_of_le hu hy
  · intro h
    exact h ⟨principal v, (ideal_valid v).1⟩ (ideal_valid v).2.1 (ideal_valid v).2.2

private theorem witness_antisymm : ∀ u v : Vertex, contains (principal v) u = true →
    contains (principal u) v = true → u = v := by decide +kernel

/-- Partial order on the 34 labels, using the nine prerequisites in `legal`. -/
@[instance_reducible] def witnessOrder : PartialOrder Vertex where
  le := WitnessLE
  lt u v := WitnessLE u v ∧ ¬ WitnessLE v u
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl u := (ideal_valid u).2.2
  le_trans _ _ _ huv hvw := (witness_le_iff _ _).mpr (fun s hs hw =>
    (witness_le_iff _ _).mp huv s hs ((witness_le_iff _ _).mp hvw s hs hw))
  le_antisymm := witness_antisymm

private theorem forced_counts : ∀ u v : Vertex, u ≠ v →
    (contains (principal v) u = true ↔ counted v u = 0) := by decide +kernel

theorem restricted_is_incomparable (u v : Vertex) :
    Restricted u v ↔ Full u v ∧ ¬WitnessLE u v ∧ ¬WitnessLE v u := by
  have hdiff : Full u v → u ≠ v := by
    have hself : ∀ z : Vertex, fullB z z = false := by decide +kernel
    rintro h rfl
    have := (full_iff _ _).mp h
    simp_all
  unfold Restricted
  by_cases he : Full u v
  · have hd := hdiff he
    have f := forced_counts u v hd
    have g := forced_counts v u hd.symm
    change (Full u v ∧ 0 < before v u) ↔ Full u v ∧
      ¬contains (principal v) u = true ∧ ¬contains (principal u) v = true
    rw [← count_correct, f, g]
    have hpos : 0 < counted u v := by
      have h := (full_iff _ _).mp he
      simp only [fullB, decide_eq_true_eq] at h
      omega
    simp [he, hpos.ne', Nat.pos_iff_ne_zero]
  · simp [he]

private theorem rank_monotone : ∀ u v : Vertex, fullB u v = true → rank u ≤ rank v := by
  decide +kernel

private def core : Finset Vertex := {12,13,26,32}
private theorem same_rank : ∀ u v : Vertex, rank u = rank v → u = v ∨ u ∈ core := by
  decide +kernel

private theorem bounded_mono {V : Type*} {w : ℕ → V} (r : V → ℕ) {k : ℕ}
    (step : ∀ i < k, r (w i) ≤ r (w (i+1))) :
    ∀ i j, i ≤ j → j ≤ k → r (w i) ≤ r (w j) := by
  intro i j hij hjk
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases h : i ≤ j
    · exact (ih h (by omega)).trans (step j (by omega))
    · simp [show i = j+1 by omega]

private theorem all_in_core {k : ℕ} {w : ℕ → Vertex} (hk : 3 ≤ k)
    (closed : w k = w 0) (steps : ∀ i < k, Full (w i) (w (i+1)))
    (inj : ∀ i < k, ∀ j < k, w i = w j → i = j) :
    ∀ i < k, w i ∈ core := by
  have hm := bounded_mono rank (fun i hi => rank_monotone _ _ ((full_iff _ _).mp (steps i hi)))
  have hr (i : ℕ) (hi : i < k) : rank (w i) = rank (w 0) := by
    exact le_antisymm (closed ▸ hm i k (by omega) (by omega)) (hm 0 i (by omega) (by omega))
  intro i hi
  by_cases h : i = 0
  · subst i
    exact (same_rank _ _ (hr 1 (by omega)).symm).resolve_left
      (fun he => by have := inj 0 (by omega) 1 (by omega) he; omega)
  · exact (same_rank _ _ (hr i hi)).resolve_left (fun he => h (inj i hi 0 (by omega) he))

private theorem full_upper {k : ℕ} (h : HasCycle Full k) : k ≤ 4 := by
  obtain ⟨hk, w, hc, he, hi⟩ := h
  have hm := all_in_core hk hc he hi
  have hcard := Finset.card_le_card_of_injOn (s := Finset.range k) (t := core) w
    (by simpa [Set.MapsTo] using hm) (by simpa [Set.InjOn] using hi)
  have card_core : core.card = 4 := by decide
  simpa only [Finset.card_range, card_core] using hcard

/-- Four different vertices in the cyclic component cannot form a restricted cycle. -/
private theorem core_no_four : ∀ a ∈ core, ∀ b ∈ core, ∀ c ∈ core, ∀ d ∈ core,
    restrictedB a b = true → restrictedB b c = true →
    restrictedB c d = true → restrictedB d a = true → a=c ∨ b=d := by
  decide +kernel

private theorem restricted_upper {k : ℕ} (h : HasCycle Restricted k) : k = 3 := by
  obtain ⟨hk,w,hc,he,hi⟩ := h
  have hf (i) (h : i < k) := (he i h).1
  have hu := full_upper (show HasCycle Full k from ⟨hk,w,hc,hf,hi⟩)
  by_contra hn
  have h4 : k = 4 := by omega
  subst k
  have hm := all_in_core hk hc hf hi
  have hed (i) (h : i < 4) := (restricted_iff _ _).mp (he i h)
  have last := hed 3 (by decide)
  rw [show 3+1 = 4 by decide, hc] at last
  rcases core_no_four _ (hm 0 (by decide)) _ (hm 1 (by decide)) _ (hm 2 (by decide))
      _ (hm 3 (by decide)) (hed 0 (by decide)) (hed 1 (by decide)) (hed 2 (by decide)) last with h|h
  · have := hi 0 (by decide) 2 (by decide) h; omega
  · have := hi 1 (by decide) 3 (by decide) h; omega

private def cycle3 (i : ℕ) : Vertex := if i = 1 then 26 else if i = 2 then 32 else 12
private def cycle4 (i : ℕ) : Vertex :=
  if i = 1 then 13 else if i = 2 then 26 else if i = 3 then 32 else 12

private theorem triangle_exists : HasCycle Restricted 3 := by
  refine ⟨by decide, cycle3, rfl, ?_, ?_⟩
  · intro i hi
    apply (restricted_iff _ _).mpr
    interval_cases i <;> decide +kernel
  · intro i hi j hj
    interval_cases i <;> interval_cases j <;> decide

private theorem four_exists : HasCycle Full 4 := by
  refine ⟨by decide, cycle4, rfl, ?_, ?_⟩
  · intro i hi
    apply (full_iff _ _).mpr
    interval_cases i <;> decide +kernel
  · intro i hi j hj
    interval_cases i <;> interval_cases j <;> decide

theorem finite_spectra (k : ℕ) :
    (HasCycle Full k ↔ k = 3 ∨ k = 4) ∧ (HasCycle Restricted k ↔ k = 3) := by
  constructor
  · constructor
    · intro h
      have := full_upper h
      have := h.1
      omega
    · rintro (rfl|rfl)
      · obtain ⟨hk,w,hc,he,hi⟩ := triangle_exists
        exact ⟨hk,w,hc,fun i h => (he i h).1,hi⟩
      · exact four_exists
  · exact ⟨restricted_upper, fun h => h ▸ triangle_exists⟩

theorem question14_counterexample : HasCycle Full 4 ∧ ¬ HasCycle Restricted 4 := by
  constructor
  · exact four_exists
  · intro h
    have := restricted_upper h
    omega

theorem discrepancy_for_witness_order : HasCycle Full 4 ∧
    ¬ HasCycle (fun u v => Full u v ∧ ¬witnessOrder.le u v ∧ ¬witnessOrder.le v u) 4 := by
  change HasCycle Full 4 ∧ ¬ HasCycle (fun u v => Full u v ∧ ¬WitnessLE u v ∧ ¬WitnessLE v u) 4
  simpa only [← restricted_is_incomparable] using question14_counterexample

#print axioms discrepancy_for_witness_order
#print axioms total_extensions
#print axioms finite_spectra
#print axioms question14_counterexample

/-! ## From linear extensions to the counted words -/
/-- The summand in the mixed-radix state encoding for each vertex. -/
private def moveTag (v : Vertex) : ℕ :=
  if v.val < 25 then 30 else if v.val < 30 then 5 else 1

private def CanPeel (s d : ℕ) : Prop :=
  (d = 30 ∧ 0 < cLen s) ∨ (d = 5 ∧ 0 < xLen s) ∨ (d = 1 ∧ 0 < yLen s)

private instance (s d : ℕ) : Decidable (CanPeel s d) := by unfold CanPeel; infer_instance

private theorem peel_size {s d : ℕ} (h : CanPeel s d) : 0 < d ∧ d ≤ s := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp_all [cLen,xLen,yLen] <;> omega

private def tip (s d : ℕ) : Vertex :=
  ⟨(if d = 30 then cLen s - 1 else if d = 5 then 24 + xLen s else 29 + yLen s) % 34,
    Nat.mod_lt _ (by decide)⟩

private theorem tip_spec {s d : ℕ} (hs : s < 780) (h : CanPeel s d) :
    moveTag (tip s d) = d ∧ contains s (tip s d) = true ∧
    ∀ b, contains (s-d) b = true ↔ contains s b = true ∧ b ≠ tip s d := by
  let P (j k : ℕ) := CanPeel j k → moveTag (tip j k) = k ∧ contains j (tip j k) = true ∧
    ∀ b, contains (j-k) b = true ↔ contains j b = true ∧ b ≠ tip j k
  have grid : ∀ (c : Fin 26) (i : Fin 30),
      P (30*c.val+i.val) 30 ∧ P (30*c.val+i.val) 5 ∧ P (30*c.val+i.val) 1 := by
    intro c
    fin_cases c <;> unfold P <;> decide +kernel
  have g : P s 30 ∧ P s 5 ∧ P s 1 := by
    simpa only [Fin.val_mk,Nat.div_add_mod] using grid ⟨s/30,by omega⟩ ⟨s%30,by omega⟩
  rcases h with ⟨rfl,hh⟩ | ⟨rfl,hh⟩ | ⟨rfl,hh⟩
  · exact g.1 (.inl ⟨rfl,hh⟩)
  · exact g.2.1 (.inr (.inl ⟨rfl,hh⟩))
  · exact g.2.2 (.inr (.inr ⟨rfl,hh⟩))

private instance (a b : Vertex) : Decidable (WitnessLE a b) :=
  inferInstanceAs (Decidable (contains (principal b) a = true))

private def removable (s : ℕ) (a : Vertex) : Prop :=
    legal s = true → contains s a = true →
    (∀ b : Vertex, contains s b = true → WitnessLE a b → b = a) →
    CanPeel s (moveTag a) ∧ a = tip s (moveTag a) ∧ legal (s-moveTag a) = true

private instance (s : ℕ) (a : Vertex) : Decidable (removable s a) := by
  unfold removable; infer_instance

/-- On the finite grid, a maximal label is the final label of its chain, and its deletion leaves a legal state. -/
private theorem maximal_removable (s : ℕ) (hs : s < 780) (a : Vertex) : removable s a := by
  have grid : ∀ (c : Fin 26) (i : Fin 30) (v : Vertex), removable (30*c.val+i.val) v := by
    intro c
    fin_cases c <;> decide +kernel
  simpa only [Fin.val_mk, Nat.div_add_mod] using grid ⟨s/30,by omega⟩ ⟨s%30,by omega⟩ a

private theorem prefix_nil_iff (s : ℕ) : [] ∈ prefixWords s ↔ s = 0 := by
  rw [prefixWords.eq_1]
  by_cases hz : s = 0
  · subst s; simp [pathBranches, taggedWords, show legal 0 = true by decide]
  · by_cases h : legal s = true <;> simp [h,hz,pathBranches,taggedWords]

private theorem prefix_cons_iff (d s : ℕ) (t : ChainWord) :
    d :: t ∈ prefixWords s ↔ legal s = true ∧ CanPeel s d ∧ t ∈ prefixWords (s-d) := by
  rw [prefixWords.eq_1]
  by_cases h : legal s = true
  · simp only [h, ite_true, pathBranches, taggedWords, List.mem_append, List.mem_map]
    by_cases hc : 0 < cLen s <;> by_cases hx : 0 < xLen s <;> by_cases hy : 0 < yLen s <;>
      by_cases hz : s = 0 <;>
      simp [hc,hx,hy,hz,CanPeel,List.cons.injEq] <;> grind
  · simp [h]

private theorem branch_nodup (seed : Bool) (c x y : List ChainWord)
    (hc : c.Nodup) (hx : x.Nodup) (hy : y.Nodup) : (pathBranches seed c x y).Nodup := by
  have hmap (d : ℕ) {l : List ChainWord} (h : l.Nodup) : (taggedWords d l).Nodup :=
    h.map (fun _ _ eq => (List.cons.inj eq).2)
  have a := hmap 30 hc
  have b := hmap 5 hx
  have e := hmap 1 hy
  cases seed <;> simp [pathBranches,List.nodup_append,taggedWords] at * <;> grind

theorem prefixWords_nodup (s : ℕ) : (prefixWords s).Nodup := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rw [prefixWords.eq_1]
    split
    · apply branch_nodup
      all_goals split
      all_goals first | exact List.nodup_nil | apply ih; simp_all [cLen,xLen,yLen]; omega

    · exact List.nodup_nil

/-- Labels in reverse chronological order, with prescribed vertex set and no inverted order comparison. -/
private structure OrderedPrefix (s : ℕ) (l : List Vertex) : Prop where
  legalState : legal s = true
  members : ∀ a, a ∈ l ↔ contains s a = true
  ordered : l.Pairwise (fun a b => ¬ WitnessLE a b)

private theorem OrderedPrefix.nodup {s l} (h : OrderedPrefix s l) : l.Nodup :=
  h.ordered.imp (fun {x y} (hxy : ¬ WitnessLE x y) (e : x = y) => hxy (e ▸ witnessOrder.le_refl y))

private theorem state_empty : ∀ s : Fin 780, (∀ a : Vertex, contains s a = false) → s.val = 0 := by
  intro s h
  have a := h 0
  have b := h 25
  have c := h 30
  simp [contains,cLen,xLen,yLen] at a b c
  omega

private theorem empty_prefix : OrderedPrefix 0 [] := by
  constructor
  · decide
  · exact by decide
  · exact .nil

private theorem OrderedPrefix.peel {s a t} (hs : s < 780) (h : OrderedPrefix s (a::t)) :
    CanPeel s (moveTag a) ∧ a = tip s (moveTag a) ∧ OrderedPrefix (s-moveTag a) t := by
  have nd := List.nodup_cons.mp h.nodup
  obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h.ordered
  have hm := maximal_removable s hs a h.legalState ((h.members a).mp List.mem_cons_self)
    (fun b hb hab => (List.mem_cons.mp ((h.members b).mpr hb)).elim id
      (fun hbt => False.elim (ha b hbt hab)))
  refine ⟨hm.1,hm.2.1,hm.2.2,?_,ht⟩
  intro b
  rw [(tip_spec hs hm.1).2.2 b, ← hm.2.1, ← h.members, List.mem_cons]
  grind

private theorem OrderedPrefix.push {s d t} (hs : s < 780) (hl : legal s = true)
    (hd : CanPeel s d) (h : OrderedPrefix (s-d) t) : OrderedPrefix s (tip s d :: t) := by
  obtain ⟨_,ha,hb⟩ := tip_spec hs hd
  refine ⟨hl,?_,List.pairwise_cons.mpr ⟨?_,h.ordered⟩⟩
  · intro b
    rw [List.mem_cons,h.members,hb]
    grind
  · intro b hbt hab
    have hsmall : contains (s-d) (tip s d) = true := (witness_le_iff _ _).mp hab
      ⟨s-d,by omega⟩ h.legalState ((h.members _).mp hbt)
    exact ((hb _).mp hsmall).2 rfl

private theorem OrderedPrefix.encode {s l} (hs : s < 780) (h : OrderedPrefix s l) :
    l.map moveTag ∈ prefixWords s := by
  induction l generalizing s with
  | nil =>
    apply (prefix_nil_iff _).mpr
    apply state_empty ⟨s,hs⟩
    intro a
    simpa using (h.members a).symm
  | cons a t ih =>
    obtain ⟨hd,_,ht⟩ := h.peel hs
    exact (prefix_cons_iff _ _ _).mpr ⟨h.legalState,hd,ih (by omega) ht⟩

private theorem decode_prefix {s w} (hs : s < 780) (hw : w ∈ prefixWords s) :
    ∃ l, OrderedPrefix s l ∧ l.map moveTag = w := by
  induction w generalizing s with
  | nil =>
    have h := (prefix_nil_iff s).mp hw
    subst s
    exact ⟨[],empty_prefix,rfl⟩
  | cons d w ih =>
    obtain ⟨hl,hd,ht⟩ := (prefix_cons_iff _ _ _).mp hw
    obtain ⟨l,h,e⟩ := ih (by omega) ht
    exact ⟨tip s d :: l,h.push hs hl hd,by simp [(tip_spec hs hd).1,e]⟩

private theorem encode_injective {s l k} (hs : s < 780) (hl : OrderedPrefix s l)
    (hk : OrderedPrefix s k) (eq : l.map moveTag = k.map moveTag) : l = k := by
  induction l generalizing s k with
  | nil => cases k <;> simp_all
  | cons a t ih =>
    cases k with
    | nil => simp at eq
    | cons b u =>
      obtain ⟨ed,et⟩ := List.cons.inj eq
      obtain ⟨_,ea,ht⟩ := hl.peel hs
      obtain ⟨_,eb,hu⟩ := hk.peel hs
      rw [← ed] at eb hu
      exact congrArg₂ List.cons (ea.trans eb.symm) (ih (by omega) ht hu et)

private theorem OrderedPrefix.sum_tags {s l} (hs : s < 780) (h : OrderedPrefix s l) :
    (l.map moveTag).sum = s := by
  induction l generalizing s with
  | nil => exact ((prefix_nil_iff _).mp (h.encode hs)).symm
  | cons a t ih =>
    obtain ⟨hd,_,ht⟩ := h.peel hs
    simp [ih (by omega) ht]
    have := peel_size hd
    omega

private theorem OrderedPrefix.drop_members {s l} (hs : s < 780) (h : OrderedPrefix s l) (n : ℕ) :
    ∀ a, contains ((l.drop n).map moveTag).sum a = true ↔ a ∈ l.drop n := by
  induction n generalizing s l with
  | zero => simp [h.sum_tags hs,h.members]
  | succ n ih =>
    cases l with
    | nil => exact by simp [contains,cLen,xLen,yLen]
    | cons a t =>
      obtain ⟨_,_,ht⟩ := h.peel hs
      exact ih (by omega) ht


/-- A suffix of a reversed word is a chronological prefix. It separates two
vertices when the first has entered that prefix and the second has not. -/
def separates (u v : Vertex) (w : ChainWord) : Prop :=
  ∃ t, t <:+ w ∧ contains t.sum u = true ∧ contains t.sum v = false


/-- A linear extension assigns distinct ranks to the vertices and preserves strict comparisons. -/
abbrev LinearExtension {n : ℕ} (P : PartialOrder (Fin n)) :=
  {f : Equiv.Perm (Fin n) // ∀ u v, P.lt u v → f u < f v}

/-- The witness partial order, explicitly distinguished from numerical order on ranks. -/
abbrev witnessPoset := witnessOrder

abbrev witnessRel := witnessPoset.lt

private def vertexWord (f : Equiv.Perm Vertex) : List Vertex :=
  List.ofFn fun i : Vertex => f.symm i.rev

private theorem vertexWord_ordered (f : LinearExtension witnessPoset) :
    OrderedPrefix 779 (vertexWord f.val) := by
  refine ⟨by decide,?_,List.pairwise_ofFn.mpr ?_⟩
  · intro a
    have ha : contains 779 a = true := (by decide : ∀ b : Vertex, contains 779 b = true) a
    exact iff_of_true (List.mem_ofFn.mpr ⟨(f.val a).rev,by simp⟩) ha
  · intro i j hij hle
    have hne : f.val.symm i.rev ≠ f.val.symm j.rev := by
      intro e
      have h := congrArg Fin.rev (f.val.symm.injective e)
      simp at h
      exact hij.ne h
    have hn : ¬ WitnessLE (f.val.symm j.rev) (f.val.symm i.rev) :=
      fun h => hne (witnessOrder.le_antisymm _ _ hle h)
    have hh := f.property _ _ ⟨hle,hn⟩
    exact (Fin.rev_lt_rev.mp (by simpa using hh) : j < i).asymm hij

private theorem vertexWord_inj : Function.Injective vertexWord := by
  intro f g he
  have eq := congrFun (List.ofFn_injective he)
  apply Equiv.symm_bijective.1
  apply Equiv.ext
  intro a
  simpa using eq a.rev

private theorem vertexWord_onto {l} (h : OrderedPrefix 779 l) :
    ∃ f : LinearExtension witnessPoset, vertexWord f.val = l := by
  have allMem (a : Vertex) : a ∈ l :=
    (h.members _).mpr ((by decide : ∀ v : Vertex, contains 779 v = true) a)
  let g := List.Nodup.getEquivOfForallMemList l h.nodup allMem
  have len : l.length = 34 := by simpa using Fintype.card_congr g
  let e : Vertex ≃ Vertex := (finCongr len.symm).trans g
  let f := e.symm.trans Fin.revPerm
  have at_index (i : Vertex) : e i = l[i.val]'(by omega) := rfl
  have hf : ∀ u v, witnessOrder.lt u v → f u < f v := by
    intro u v huv
    change (e.symm u).rev < (e.symm v).rev
    apply Fin.rev_lt_rev.mpr
    by_contra! hh
    have ne : e.symm u ≠ e.symm v := by
      intro e'
      obtain rfl := e.symm.injective e'
      exact huv.2 huv.1
    have hh' : e.symm u < e.symm v := lt_of_le_of_ne hh ne
    have hp := List.pairwise_iff_getElem.mp h.ordered (e.symm u).val (e.symm v).val
      (by omega) (by omega) hh'
    rw [← at_index _, ← at_index _, e.apply_symm_apply,e.apply_symm_apply] at hp
    exact hp huv.1
  refine ⟨⟨f,hf⟩,List.ext_getElem (by simp [vertexWord,len]) ?_⟩
  intro i hi hi'
  simp only [vertexWord, List.getElem_ofFn]
  change e (Fin.rev (Fin.rev ⟨i,by omega⟩)) = _
  rw [Fin.rev_rev,at_index]

/-- Read the chain tags from a rank permutation. Conversely the last unused
vertex of the indicated chain recovers every label in a counted word. -/
noncomputable def extensionWordEquiv :
    LinearExtension witnessPoset ≃ {w : ChainWord // w ∈ prefixWords 779} :=
  Equiv.ofBijective (fun f => ⟨(vertexWord f.val).map moveTag,
    (vertexWord_ordered f).encode (by decide)⟩) <| by
    constructor
    · intro f g he
      apply Subtype.ext
      exact vertexWord_inj (encode_injective (by decide)
        (vertexWord_ordered f) (vertexWord_ordered g) (congrArg Subtype.val he))
    · rintro ⟨w,hw⟩
      obtain ⟨l,hl,rfl⟩ := decode_prefix (by decide) hw
      obtain ⟨f,rfl⟩ := vertexWord_onto hl
      exact ⟨f,rfl⟩

private theorem before_cutoff (f : Equiv.Perm Vertex) (a : Vertex) (n : ℕ) :
    a ∈ (vertexWord f).drop n ↔ n ≤ (f a).rev.val := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j,hj,ha⟩
    simp only [vertexWord, List.getElem_ofFn] at ha
    have eq := congrArg (fun x => (f x).rev.val) ha
    simp only [Equiv.apply_symm_apply,Fin.rev_rev,Fin.val_mk] at eq
    omega
  · intro hn
    have hbound := (f a).rev.isLt
    refine ⟨(f a).rev.val-n,by simp only [vertexWord,List.length_ofFn]; omega,?_⟩
    simp only [vertexWord, List.getElem_ofFn]
    have ei : (⟨n+((f a).rev.val-n),by omega⟩ : Vertex) = (f a).rev :=
      Fin.ext (by change n+((f a).rev.val-n) = (f a).rev.val; omega)
    rw [ei,Fin.rev_rev,Equiv.symm_apply_apply]

/-- A cut between two ranks is exactly a suffix of the reversed word containing
the first vertex but still omitting the second. -/
theorem extensionWordEquiv_separates (f : LinearExtension witnessPoset) (u v : Vertex) :
    f.val u < f.val v ↔ separates u v (extensionWordEquiv f).val := by
  let w := (vertexWord f.val).map moveTag
  have mem (a : Vertex) (n : ℕ) : contains (w.drop n).sum a = true ↔ n ≤ (f.val a).rev.val := by
    rw [← before_cutoff]
    simpa [w, List.map_drop] using (vertexWord_ordered f).drop_members (by decide) n a
  change f.val u < f.val v ↔ ∃ t, t <:+ w ∧ contains t.sum u = true ∧ contains t.sum v = false
  constructor
  · intro h
    let n := (f.val u).rev.val
    refine ⟨w.drop n,List.drop_suffix _ _,(mem _ _).mpr le_rfl,?_⟩
    exact Bool.eq_false_iff.mpr (fun hh => (not_le_of_gt (Fin.rev_lt_rev.mpr h)) ((mem _ _).mp hh))
  · rintro ⟨t,ht,hu,hv⟩
    rw [List.suffix_iff_eq_drop] at ht
    rw [ht] at hu hv
    have hu' := (mem _ _).mp hu
    have hv' := mt (mem v _).mpr (Bool.eq_false_iff.mp hv)
    exact Fin.rev_lt_rev.mp (show (f.val v).rev.val < (f.val u).rev.val by omega)

#print axioms prefixWords_nodup
#print axioms extensionWordEquiv
#print axioms extensionWordEquiv_separates


/-! ## Counting extensions that put one vertex before another -/

private def markedTerm (u v : Vertex) (M : ℕ → ℕ) (a b : ℕ) :=
  M a + (if contains a u = false ∧ contains b u = true ∧ contains b v = false
    then prefixPaths a else 0)

private theorem word_state {s : ℕ} (hs : s < 780) {w : ChainWord} (hw : w ∈ prefixWords s) :
    w.sum = s ∧ ∀ t, t <:+ w → ∀ u, contains t.sum u = true → contains s u = true := by
  induction w generalizing s with
  | nil =>
    obtain rfl := (prefix_nil_iff s).mp hw
    simp
  | cons d l ih =>
    obtain ⟨_,step,hl⟩ := (prefix_cons_iff d s l).mp hw
    obtain ⟨_,le⟩ := peel_size step
    obtain ⟨sum,mono⟩ := ih (by omega) hl
    have top : (d :: l).sum = s := by simp [sum]; omega
    refine ⟨top, fun t ht u hu => ?_⟩
    rcases List.suffix_cons_iff.mp ht with rfl|tail
    · rwa [top] at hu
    · exact ((tip_spec hs step).2.2 u |>.mp (mono _ tail u hu)).1

private theorem separates_cons (d : ℕ) (l : ChainWord) (u v : Vertex) :
    separates u v (d :: l) ↔
    (contains (d+l.sum) u = true ∧ contains (d+l.sum) v = false) ∨ separates u v l := by
  simp [separates, List.suffix_cons_iff, or_and_right, exists_or]

private noncomputable def separatedCount (u v : Vertex) (s : ℕ) : ℕ := by
  classical exact (prefixWords s).countP fun w => decide (separates u v w)

private theorem counted_branch (u v : Vertex) {s d : ℕ} (hs : s < 780) (step : CanPeel s d) :
    (taggedWords d (prefixWords (s-d))).countP
      (fun w => @decide (separates u v w) (Classical.propDecidable _)) =
    markedTerm u v (separatedCount u v) (s-d) s := by
  classical
  obtain ⟨_,le⟩ := peel_size step
  rw [taggedWords, List.countP_map]
  by_cases event : contains (s-d) u = false ∧ contains s u = true ∧ contains s v = false
  · have absent : separatedCount u v (s-d) = 0 := by
      apply List.countP_eq_zero.mpr
      intro w hw he
      obtain ⟨t,ht,hu,_⟩ := of_decide_eq_true he
      have := (word_state (by omega) hw).2 t ht u hu
      simp_all
    rw [markedTerm, ite_eq_left event, absent, Nat.zero_add, ← prefixWords_length]
    apply List.countP_eq_length.mpr
    intro w hw
    simp only [Function.comp_apply, decide_eq_true_eq, separates_cons]
    rw [(word_state (by omega) hw).1, Nat.add_sub_of_le le]
    exact Or.inl event.2
  · rw [markedTerm, ite_eq_right event, Nat.add_zero]
    apply List.countP_congr
    intro w hw
    simp only [Function.comp_apply, decide_eq_true_eq, separates_cons]
    rw [(word_state (by omega) hw).1, Nat.add_sub_of_le le]
    refine ⟨?_, Or.inr⟩
    rintro (⟨hu,hv⟩|h)
    · refine ⟨w, ⟨[], rfl⟩, ?_, ?_⟩ <;> rw [(word_state (by omega) hw).1]
      · cases h : contains (s-d) u <;> simp_all
      · cases h : contains (s-d) v
        · rfl
        · have := ((tip_spec hs step).2.2 v |>.mp h).1
          simp_all
    · exact h

private theorem separated_recurrence (u v : Vertex) (s : ℕ) (hs : s < 780) :
    separatedCount u v s = if legal s then
      (if 0 < cLen s then markedTerm u v (separatedCount u v) (s-30) s else 0) +
      (if 0 < xLen s then markedTerm u v (separatedCount u v) (s-5) s else 0) +
      (if 0 < yLen s then markedTerm u v (separatedCount u v) (s-1) s else 0) else 0 := by
  classical
  unfold separatedCount
  rw [prefixWords.eq_1]
  split
  · simp only [pathBranches, List.countP_append]
    have zero : ¬ separates u v [] := by
      simp [separates, contains, cLen, xLen, yLen]
    have seed : ((if decide (s = 0) then [[]] else []) : List ChainWord).countP
        (fun w => decide (separates u v w)) = 0 := by split <;> simp [zero]
    rw [seed, Nat.zero_add]
    congr 1
    · congr 1
      · split
        · exact counted_branch u v hs (Or.inl ⟨rfl,by assumption⟩)
        · rfl
      · split
        · exact counted_branch u v hs (Or.inr (Or.inl ⟨rfl,by assumption⟩))
        · rfl
    · split
      · exact counted_branch u v hs (Or.inr (Or.inr ⟨rfl,by assumption⟩))
      · rfl
  · rfl

private def canBack (d s : ℕ) : Bool :=
  if d = 30 then 0 < cLen s else if d = 5 then 0 < xLen s else 0 < yLen s

private def canFwd (d s : ℕ) : Bool :=
  if d = 30 then cLen s < 25 else if d = 5 then xLen s < 5 else yLen s < 4

private def ends (d : ℕ) : List (ℕ × ℕ) :=
  (List.range 780).filterMap fun s => if canBack d s then some (s-d,s) else none

private def starts (d : ℕ) : List (ℕ × ℕ) :=
  (List.range 780).filterMap fun s => if canFwd d s then some (s,s+d) else none

-- Reading one axis in either direction gives the same ordered list of oriented edges.
private theorem enumerations_match :
    ends 30 = starts 30 ∧ ends 5 = starts 5 ∧ ends 1 = starts 1 := by decide +kernel

private def edges := starts 30 ++ starts 5 ++ starts 1

private def marks (u : Vertex) (ab : ℕ × ℕ) : Bool :=
  !contains ab.1 u && contains ab.2 u

private theorem edges_marking (u : Vertex) :
    edges.filter (marks u) = (cuts u).map (fun (s,d) => (s,s+d)) := by
  fin_cases u <;> decide +kernel

private def stateSum (f : ℕ → ℕ) := ((List.range 780).map f).sum

private def edgeSum (l : List (ℕ × ℕ)) (F : ℕ → ℕ → ℕ) :=
  (l.map fun (a,b) => F a b).sum

private def incoming (F : ℕ → ℕ → ℕ) (s : ℕ) :=
  (if canBack 30 s then F (s-30) s else 0) +
  (if canBack 5 s then F (s-5) s else 0) +
  (if canBack 1 s then F (s-1) s else 0)

private def outgoing (F : ℕ → ℕ → ℕ) (s : ℕ) :=
  (if canFwd 30 s then F s (s+30) else 0) +
  (if canFwd 5 s then F s (s+5) else 0) +
  (if canFwd 1 s then F s (s+1) else 0)

private theorem sum_filterMap_score {α β : Type*} (l : List α) (p : α → Bool)
    (edge : α → β) (cost : β → ℕ) :
    ((l.filterMap fun s => if p s then some (edge s) else none).map cost).sum =
      (l.map fun s => if p s then cost (edge s) else 0).sum := by
  induction l with
  | nil => rfl
  | cons s l ih => cases h : p s <;> simp [h,ih]

private theorem sum_incoming (F : ℕ → ℕ → ℕ) :
    stateSum (incoming F) = edgeSum edges F := by
  have axis (d : ℕ) :
      edgeSum (ends d) F = stateSum (fun s => if canBack d s then F (s-d) s else 0) :=
    sum_filterMap_score _ _ (fun s => (s-d,s)) (fun (a,b) => F a b)
  obtain ⟨hc,hx,hy⟩ := enumerations_match
  unfold stateSum incoming edges edgeSum
  simp only [List.sum_map_add,List.map_append,List.sum_append]
  exact congrArg₂ Nat.add (congrArg₂ Nat.add ((axis 30).symm.trans (congrArg (edgeSum · F) hc))
    ((axis 5).symm.trans (congrArg (edgeSum · F) hx)))
    ((axis 1).symm.trans (congrArg (edgeSum · F) hy))

private theorem sum_outgoing (F : ℕ → ℕ → ℕ) :
    stateSum (outgoing F) = edgeSum edges F := by
  have axis (d : ℕ) :
      edgeSum (starts d) F = stateSum (fun s => if canFwd d s then F s (s+d) else 0) :=
    sum_filterMap_score _ _ (fun s => (s,s+d)) (fun (a,b) => F a b)
  unfold stateSum outgoing edges edgeSum
  simp only [List.sum_map_add,List.map_append,List.sum_append]
  exact congrArg₂ Nat.add (congrArg₂ Nat.add (axis 30).symm (axis 5).symm) (axis 1).symm

private theorem stateSum_congr {f g : ℕ → ℕ} (h : ∀ s, s < 780 → f s = g s) :
    stateSum f = stateSum g :=
  congrArg List.sum (List.map_congr_left fun s hs => h s (List.mem_range.mp hs))

private theorem stateSum_terminal (n : ℕ) :
    stateSum (fun s => if s = 779 then n else 0) = n := by
  have h : ((List.range 779).map (fun s => if s = 779 then n else 0)) =
      (List.range 779).map (fun _ => 0) := List.map_congr_left fun s hs => by
    simp [(List.mem_range.mp hs).ne]
  unfold stateSum
  rw [show 780 = 779+1 by rfl, List.range_succ, List.map_append, List.sum_append, h]
  simp

private theorem sum_filter_score {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    (l.map fun s => if p s then f s else 0).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons s l ih => cases h : p s <;> simp [h,ih]

/-- Weight the marked-prefix recurrence at each state by its suffix count. Every carried
term appears once at each end of its edge, leaving just the marked cut and the terminal value. -/
private theorem marked_grid_sum (u v : Vertex) (M : ℕ → ℕ)
    (rec : ∀ s, s < 780 → M s = if legal s then
      (if 0 < cLen s then markedTerm u v M (s-30) s else 0) +
      (if 0 < xLen s then markedTerm u v M (s-5) s else 0) +
      (if 0 < yLen s then markedTerm u v M (s-1) s else 0) else 0) :
    M 779 = before u v := by
  let carry (a b : ℕ) := M a * suffix b
  let cut (a b : ℕ) := if marks u (a,b) then
    (if contains b v then 0 else prefixPaths a * suffix b) else 0
  have weighted (a b : ℕ) : markedTerm u v M a b * suffix b = carry a b + cut a b := by
    cases ha : contains a u <;> cases hb : contains b u <;> cases hv : contains b v <;>
      simp [carry,cut,marks,markedTerm,ha,hb,hv,Nat.add_mul]
  have inc : stateSum (fun s => M s * suffix s) =
      edgeSum edges (fun a b => carry a b + cut a b) := by
    rw [← sum_incoming]
    apply stateSum_congr
    intro s hs
    by_cases hl : legal s = true
    · simp [rec s hs, hl, incoming, canBack, Nat.add_mul, ite_mul, weighted]
    · have sn : s < 779 := by
        by_contra hn
        have eq : s = 779 := by omega
        exact hl (eq ▸ (by decide : legal 779 = true))
      have sz : suffix s = 0 := by rw [suffix.eq_1]; simp [sn,hl]
      simp [rec s hs, hl, sz, incoming, ← weighted]
  have out : stateSum (fun s => M s * suffix s) =
      M 779 + edgeSum edges carry := by
    rw [← sum_outgoing, ← stateSum_terminal (M 779)]
    change _ = ((List.range 780).map _).sum + ((List.range 780).map _).sum
    rw [← List.sum_map_add]
    apply stateSum_congr
    intro s hs
    by_cases sn : s = 779
    · subst s
      have term : suffix 779 = 1 := by rw [suffix.eq_1]; decide
      simp [term, outgoing, canFwd, cLen, xLen, yLen]
    · have lt : s < 779 := by omega
      by_cases hl : legal s = true
      · rw [suffix.eq_1]
        simp [sn, lt, hl, carry, outgoing, canFwd, Nat.mul_add, mul_ite]
      · have mz : M s = 0 := by simp [rec s hs, hl]
        simp [mz, sn, outgoing, canFwd, carry]
  have splitEdges : edgeSum edges (fun a b => carry a b + cut a b) =
      edgeSum edges carry + edgeSum edges cut := List.sum_map_add
  have cutEdges : edgeSum edges cut = before u v := by
    unfold edgeSum
    change (edges.map (fun ab => if marks u ab then
      (if contains ab.2 v then 0 else prefixPaths ab.1 * suffix ab.2) else 0)).sum = _
    rw [sum_filter_score, edges_marking, List.map_map]
    rfl
  rw [splitEdges,cutEdges] at inc
  omega


private theorem card_word_entries (ws : List ChainWord) (h : ws.Nodup) :
    Fintype.card {w // w ∈ ws} = ws.length :=
  (Fintype.card_of_subtype ws.toFinset fun _ => List.mem_toFinset).trans
    (List.toFinset_card_of_nodup h)

open scoped Classical in
/-- The verified total counts ordinary rank permutations of the witness order. -/
theorem card_linear_extensions :
    Fintype.card {f : Equiv.Perm (Fin 34) // ∀ u v, witnessRel u v → f u < f v} = 4225719 := by
  calc
    _ = _ := Fintype.card_congr extensionWordEquiv
    _ = _ := card_word_entries _ (prefixWords_nodup 779)
    _ = _ := (prefixWords_length 779).trans total_extensions

open scoped Classical in
/-- Every cut count is the number of ordinary linear extensions ranking u before v. -/
theorem card_linear_extensions_before (u v : Vertex) :
    Fintype.card {f : LinearExtension witnessOrder // f.val u < f.val v} = before u v := by
  let ws := prefixWords 779
  let p (w : ChainWord) := separates u v w
  let filtered := ws.filter (fun w => decide (p w))
  let restricted := extensionWordEquiv.subtypeEquiv (q := fun w => p w.val)
    (fun f => extensionWordEquiv_separates f u v)
  let flatten := Equiv.subtypeSubtypeEquivSubtypeInter (fun w => w ∈ ws) p
  let entries : {w // w ∈ ws ∧ p w} ≃ {w // w ∈ filtered} :=
    Equiv.subtypeEquivRight fun w => by simp [filtered]
  calc
    _ = _ := Fintype.card_congr (restricted.trans (flatten.trans entries))
    _ = filtered.length := card_word_entries filtered ((prefixWords_nodup 779).filter _)
    _ = separatedCount u v 779 := List.countP_eq_length_filter.symm
    _ = _ := marked_grid_sum u v _ (separated_recurrence u v)

open scoped Classical in
/-- Strict majority, using only cardinalities of order-preserving rank permutations. -/
def extensionMajority (u v : Vertex) : Prop :=
  Fintype.card {f : Equiv.Perm (Fin 34) // ∀ a b, witnessRel a b → f a < f b} <
    2 * Fintype.card {f : LinearExtension witnessOrder // f.val u < f.val v}

private theorem extensionMajority_iff (u v : Vertex) : extensionMajority u v ↔ Full u v := by
  simp only [extensionMajority, Full, card_linear_extensions, total_extensions,
    card_linear_extensions_before]

/-- The two cycle spectra for the majority votes of actual linear extensions. -/
theorem linear_extension_spectra (k : ℕ) :
    (HasCycle extensionMajority k ↔ k = 3 ∨ k = 4) ∧
    (HasCycle (fun u v => extensionMajority u v ∧ ¬witnessOrder.le u v ∧ ¬witnessOrder.le v u) k
      ↔ k = 3) := by
  have full : extensionMajority = Full :=
    funext fun u => funext fun v => propext (extensionMajority_iff u v)
  have restricted : (fun u v => Full u v ∧ ¬witnessOrder.le u v ∧ ¬witnessOrder.le v u) = Restricted :=
    funext fun u => funext fun v => propext (restricted_is_incomparable u v).symm
  rw [full, restricted]
  exact finite_spectra k

open scoped Classical in
/-- Question 14 fails on 34 vertices with the usual permutation definition of a
linear extension and the ordinary incomparability relation of the witness order. -/
theorem question14_counterexample_linear_extensions :
    Fintype.card {f : Equiv.Perm (Fin 34) // ∀ u v, witnessRel u v → f u < f v} = 4225719 ∧
    HasCycle extensionMajority 4 ∧
    ¬ HasCycle (fun u v => extensionMajority u v ∧ ¬witnessOrder.le u v ∧ ¬witnessOrder.le v u) 4 := by
  obtain ⟨full,restricted⟩ := linear_extension_spectra 4
  exact ⟨card_linear_extensions, full.mpr (Or.inr rfl), fun h => (by decide : (4:ℕ) ≠ 3) (restricted.mp h)⟩

#print axioms cycle_length_of_vertex_cover
#print axioms cycle_from_band
#print axioms pre_correct
#print axioms post_correct
#print axioms witnessOrder
#print axioms card_linear_extensions
#print axioms card_linear_extensions_before
#print axioms linear_extension_spectra
#print axioms question14_counterexample_linear_extensions

end GuptaPosetQ14
