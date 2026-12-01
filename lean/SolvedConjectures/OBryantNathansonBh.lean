import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Instances.Rat
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.ModEq
import Mathlib.Tactic.Tauto
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Cast.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
/-!
# Greedy B_h sets

The main theorem, `greedyTerm_quasipolynomial_degree`, gives an eventual rational
polynomial on each residue class for every fixed index, with its exact degree.
The proof constructs a semilinear graph for each bounded base digit of the
minimum. The period and the threshold are existential.

The weights below list the positive elements in reverse order of insertion.
A count vector of size at most `h` specifies a multiset of exactly `h`
summands after padding with zeros. Distinct count vectors give distinct
padded multisets whenever the listed weights are distinct and positive.

The first three terms follow Appendix A of *Bounds for Greedy B_h-sets*, https://arxiv.org/abs/2312.10910.
For arbitrary prefix length, the counting bounds below limit the multiplicity
of a new summand in a collision uniformly in the order `h`.
-/

namespace OBryantNathansonBh

/-- Multiplicities of the listed positive summands. -/
def Counts : List ℕ → Type
  | [] => Unit
  | _ :: ws => ℕ × Counts ws

def size : (ws : List ℕ) → Counts ws → ℕ
  | [], _ => 0
  | _ :: ws, (a, b) => a + size ws b

def weight : (ws : List ℕ) → Counts ws → ℕ
  | [], _ => 0
  | w :: ws, (a, b) => a * w + weight ws b

/-- Coordinates are indexed from the latest positive summand to the first. -/
def countsOfVector : (ws : List ℕ) → (Fin ws.length → ℕ) → Counts ws
  | [], _ => ()
  | _ :: ws, a => (a 0, countsOfVector ws (fun i => a i.succ))

theorem countsOfVector_surjective (ws : List ℕ) :
    Function.Surjective (countsOfVector ws) := by
  induction ws with
  | nil => rintro ⟨⟩; exact ⟨fun _ => 0, rfl⟩
  | cons w ws ih =>
    rintro ⟨c, t⟩
    obtain ⟨a, rfl⟩ := ih t
    exact ⟨Fin.cons c a, by simp [countsOfVector, Fin.cons_zero, Fin.cons_succ]; rfl⟩

theorem size_countsOfVector (ws : List ℕ) (a : Fin ws.length → ℕ) :
    size ws (countsOfVector ws a) = ∑ i, a i := by
  induction ws with
  | nil => simp [size]
  | cons w ws ih =>
    exact (congrArg (a 0 + ·) (ih fun i => a i.succ)).trans
      (Fin.sum_univ_succ (n := ws.length) a).symm

theorem weight_countsOfVector (ws : List ℕ) (a : Fin ws.length → ℕ) :
    weight ws (countsOfVector ws a) = ∑ i, a i * ws.get i := by
  induction ws with
  | nil => simp [weight]
  | cons w ws ih =>
    exact (congrArg (a 0 * w + ·) (ih fun i => a i.succ)).trans
      (Fin.sum_univ_succ (n := ws.length) (fun i => a i * (w :: ws).get i)).symm

def IsBh (h : ℕ) (ws : List ℕ) : Prop :=
  ∀ a b : Counts ws, size ws a ≤ h → size ws b ≤ h →
    weight ws a = weight ws b → a = b

def IsGreedyNext (h : ℕ) (ws : List ℕ) (x : ℕ) : Prop :=
  ws.headD 0 < x ∧ IsBh h (x :: ws) ∧
    ∀ y, ws.headD 0 < y → IsBh h (y :: ws) → x ≤ y

def largest (ws : List ℕ) : ℕ := ws.foldr max 0

theorem weight_le_size_mul_largest (ws : List ℕ) (a : Counts ws) :
    weight ws a ≤ size ws a * largest ws := by
  induction ws with
  | nil => simp [weight, size]
  | cons w ws ih =>
    obtain ⟨c, d⟩ := a
    change c * w + weight ws d ≤ (c + size ws d) * max w (largest ws)
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left c (le_max_left ..))
      (Nat.le_trans (ih d) (Nat.mul_le_mul_left _ (le_max_right ..)))

/-- Every candidate above all old h-term sums gives a valid extension. -/
theorem isBh_cons_of_large {h x : ℕ} {ws : List ℕ} (hs : IsBh h ws)
    (hx : h * largest ws < x) : IsBh h (x :: ws) := by
  rintro ⟨a, u⟩ ⟨b, v⟩ hau hbv he
  change a + size ws u ≤ h at hau
  change b + size ws v ≤ h at hbv
  change a*x + weight ws u = b*x + weight ws v at he
  have ub (t : Counts ws) (ht : size ws t ≤ h) : weight ws t < x :=
    lt_of_le_of_lt (Nat.le_trans (weight_le_size_mul_largest ws t)
      (Nat.mul_le_mul_right _ ht)) hx
  have hu := ub u (by omega)
  have hv := ub v (by omega)
  have strict (i j : ℕ) (hij : i < j) : i*x + x ≤ j*x := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right x (show i+1 ≤ j from hij)
  have hab : a = b := by
    rcases lt_trichotomy a b with hh|hh|hh
    · have := strict a b hh; omega
    · exact hh
    · have := strict b a hh; omega
  subst b
  exact Prod.ext rfl (hs u v (by omega) (by omega) (by omega))

theorem exists_greedyNext {h : ℕ} {ws : List ℕ} (hs : IsBh h ws) :
    ∃ x, IsGreedyNext h ws x := by
  classical
  let P := fun x => ws.headD 0 < x ∧ IsBh h (x :: ws)
  have hp : ∃ x, P x := by
    refine ⟨max (ws.headD 0) (h * largest ws) + 1, ?_, ?_⟩
    · omega
    · apply isBh_cons_of_large hs
      omega
  exact ⟨Nat.find hp, (Nat.find_spec hp).1, (Nat.find_spec hp).2,
    fun y hy hy' => Nat.find_min' hp (show P y from ⟨hy, hy'⟩)⟩

theorem greedyNext_unique {h x y : ℕ} {ws : List ℕ}
    (hx : IsGreedyNext h ws x) (hy : IsGreedyNext h ws y) : x = y :=
  le_antisymm (hx.2.2 _ hy.1 hy.2.1) (hy.2.2 _ hx.1 hx.2.1)

theorem greedy_first (h : ℕ) : IsGreedyNext h [] 1 := by
  refine ⟨by decide, ?_, fun y hy _ => hy⟩
  rintro ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩ _ _ he
  exact Prod.ext (by simpa [weight] using he) rfl

theorem greedy_second {h : ℕ} (hh : 0 < h) : IsGreedyNext h [1] (h+1) := by
  refine ⟨by simpa using hh, isBh_cons_of_large (greedy_first h).2.1 (by simp [largest]), ?_⟩
  intro y _ hy
  by_contra! hlt
  have he := hy (1, 0, ()) (0, y, ()) (by simp [size]; omega)
    (by simp [size]; omega) (by simp [weight])
  exact Nat.noConfusion (show 1 = 0 from congrArg Prod.fst he)

theorem greedy_third {h : ℕ} (hh : 0 < h) :
    IsGreedyNext h [h+1, 1] (h*(h+1)+1) := by
  have h0 : h+1 ≤ h*(h+1) := by
    simpa using Nat.mul_le_mul_right (h+1) (show 1 ≤ h from hh)
  refine ⟨by change h+1 < h*(h+1)+1; omega, isBh_cons_of_large (greedy_second hh).2.1
    (by simp [largest]), ?_⟩
  intro y _ hy
  by_contra! hlt
  have hyb : y ≤ h*(h+1) := by omega
  let q := y / (h+1)
  let r := y % (h+1)
  have hr : r < h+1 := Nat.mod_lt _ (by omega)
  have hqr : r + q*(h+1) = y := by
    simpa [r, q, Nat.mul_comm] using Nat.mod_add_div y (h+1)
  have qle : q ≤ h := (Nat.div_le_of_le_mul
    (by simpa [Nat.mul_comm] using hyb))
  by_cases hplus : r+q ≤ h
  · have he := hy (1, 0, 0, ()) (0, q, r, ())
      (by simp [size]; omega) (by simp [size]; omega)
      (by simp [weight]; omega)
    exact Nat.noConfusion (show 1 = 0 from congrArg Prod.fst he)
  · have qlt : q < h := by
      by_contra! bad
      have eq : q = h := by omega
      rw [eq] at hqr
      omega
    have hrem : 2 ≤ r := by omega
    have hs : 1+(h+1-r) ≤ h := by omega
    have hv : y + (h+1-r) = (q+1)*(h+1) := by rw [Nat.add_mul]; omega
    have he := hy (1, 0, h+1-r, ()) (0, q+1, 0, ())
      (by simp [size]; omega) (by simp [size]; omega)
      (by simpa [weight] using hv)
    exact Nat.noConfusion (show 1 = 0 from congrArg Prod.fst he)

/-- The two sides use different numbers of the new summand after cancellation. -/
def Collision (h : ℕ) (ws : List ℕ) (x q : ℕ) : Prop :=
  0 < q ∧ ∃ a b : Counts ws, size ws a ≤ h ∧ q + size ws b ≤ h ∧
    weight ws a = q*x + weight ws b

theorem not_isBh_cons_iff {h x : ℕ} {ws : List ℕ} (hs : IsBh h ws) :
    ¬IsBh h (x :: ws) ↔ ∃ q, Collision h ws x q := by
  classical
  constructor
  · intro bad
    unfold IsBh at bad
    push Not at bad
    obtain ⟨⟨i, a⟩, ⟨j, b⟩, hi, hj, he, hne⟩ := bad
    change i + size ws a ≤ h at hi
    change j + size ws b ≤ h at hj
    change i*x + weight ws a = j*x + weight ws b at he
    have make (u v : ℕ) (a b : Counts ws) (hlt : u < v)
        (ha : u + size ws a ≤ h) (hb : v + size ws b ≤ h)
        (eq : u*x + weight ws a = v*x + weight ws b) :
        ∃ q, Collision h ws x q := by
      refine ⟨v-u, by omega, a, b, by omega, by omega, ?_⟩
      have decomp : v = (v-u) + u := by omega
      have mul_eq : v*x = (v-u)*x + u*x := by rw [← Nat.add_mul, ← decomp]
      rw [mul_eq] at eq
      omega
    rcases lt_trichotomy i j with hlt|heq|hgt
    · exact make i j a b hlt hi hj he
    · subst j
      exact (hne (Prod.ext rfl (hs a b (by omega) (by omega) (by omega)))).elim
    · exact make j i b a hgt hj hi he.symm
  · rintro ⟨q, hq, a, b, ha, hb, he⟩ hbh
    have eq := hbh (0, a) (q, b) (by simpa [size] using ha) hb (by simpa [weight] using he)
    have : 0 = q := congrArg Prod.fst eq
    omega

theorem collision_mul_le {h x q : ℕ} {ws : List ℕ} (hc : Collision h ws x q) :
    q*x ≤ h * largest ws := by
  obtain ⟨_, a, b, ha, _, e⟩ := hc
  calc
    q*x ≤ weight ws a := by omega
    _ ≤ size ws a * largest ws := weight_le_size_mul_largest ..
    _ ≤ h * largest ws := Nat.mul_le_mul_right _ ha

/-- The subtype carries the invariant needed to choose the next term. -/
noncomputable def prefixWithProof (h : ℕ) : (k : ℕ) → {ws : List ℕ // IsBh h ws}
  | 0 => ⟨[], by rintro ⟨⟩ ⟨⟩ _ _ _; rfl⟩
  | k+1 =>
    let prev := prefixWithProof h k
    let ext := exists_greedyNext prev.property
    ⟨Classical.choose ext :: prev.val, (Classical.choose_spec ext).2.1⟩

noncomputable def greedyPrefix (h k : ℕ) : List ℕ := (prefixWithProof h k).val

noncomputable def greedyTerm (h k : ℕ) : ℕ := (greedyPrefix h k).headD 0

@[simp] theorem greedyPrefix_zero (h : ℕ) : greedyPrefix h 0 = [] := rfl

theorem greedyPrefix_isBh (h k : ℕ) : IsBh h (greedyPrefix h k) :=
  (prefixWithProof h k).property

theorem greedyPrefix_succ (h k : ℕ) :
    greedyPrefix h (k+1) = greedyTerm h (k+1) :: greedyPrefix h k := rfl

theorem greedyTerm_spec (h k : ℕ) :
    IsGreedyNext h (greedyPrefix h k) (greedyTerm h (k+1)) :=
  Classical.choose_spec (exists_greedyNext (prefixWithProof h k).property)

@[simp] theorem greedyPrefix_length (h k : ℕ) : (greedyPrefix h k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [greedyPrefix_succ]; simp [ih]

theorem greedyPrefix_get (h k : ℕ) (i : Fin (greedyPrefix h k).length) :
    (greedyPrefix h k).get i = greedyTerm h (k-i.val) := by
  suffices aux : ∀ (n : ℕ) (ws : List ℕ), ws = greedyPrefix h n →
      ∀ j : Fin ws.length, ws.get j = greedyTerm h (n-j.val) from
    aux k _ rfl i
  intro n
  induction n with
  | zero =>
    rintro _ rfl j
    exact Fin.elim0 j
  | succ n ih =>
    intro ws e
    rw [greedyPrefix_succ] at e
    subst ws
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · simpa only [List.get_cons_succ', Fin.val_succ, Nat.succ_sub_succ_eq_sub]
        using ih _ rfl i

theorem collision_greedyPrefix_iff (h k x q : ℕ) :
    Collision h (greedyPrefix h k) x q ↔ 0 < q ∧
      ∃ a b : Fin k → ℕ, (∑ j, a j) ≤ h ∧ q + (∑ j, b j) ≤ h ∧
        (∑ j, a j * greedyTerm h (k-j.val)) =
          q*x + ∑ j, b j * greedyTerm h (k-j.val) := by
  let ws := greedyPrefix h k
  have hl : ws.length = k := greedyPrefix_length h k
  let conv (a : Fin k → ℕ) : Counts ws := countsOfVector ws (fun i => a (i.cast hl))
  have onto : Function.Surjective conv := by
    intro z
    obtain ⟨v, rfl⟩ := countsOfVector_surjective ws z
    exact ⟨fun j => v (j.cast hl.symm), rfl⟩
  have lensum (v : Fin k → ℕ) : (∑ i : Fin ws.length, v (i.cast hl)) = ∑ j, v j :=
    Equiv.sum_comp (finCongr hl) v
  have sz (a : Fin k → ℕ) : size ws (conv a) = ∑ j, a j :=
    (size_countsOfVector ..).trans (lensum a)
  have wt (a : Fin k → ℕ) : weight ws (conv a) = ∑ j, a j * greedyTerm h (k-j.val) := by
    dsimp only [conv]
    rw [weight_countsOfVector]
    simp only [ws, greedyPrefix_get]
    exact lensum (fun j => a j * greedyTerm h (k-j.val))
  change (0 < q ∧ ∃ a b : Counts ws, _) ↔ _
  constructor
  · rintro ⟨hq, a, b, h1, h2, e⟩
    obtain ⟨a, rfl⟩ := onto a
    obtain ⟨b, rfl⟩ := onto b
    exact ⟨hq, a, b, by rwa [sz] at h1, by rwa [sz] at h2, by rwa [wt, wt] at e⟩
  · rintro ⟨hq, a, b, h1, h2, e⟩
    exact ⟨hq, conv a, conv b, by rwa [sz], by rwa [sz], by rwa [wt, wt]⟩

theorem greedyTerm_lt_succ (h k : ℕ) : greedyTerm h k < greedyTerm h (k+1) :=
  (greedyTerm_spec h k).1

theorem largest_greedyPrefix (h k : ℕ) : largest (greedyPrefix h k) = greedyTerm h k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [greedyPrefix_succ]
    change max (greedyTerm h (k+1)) (largest (greedyPrefix h k)) = _
    rw [ih, max_eq_left (Nat.le_of_lt (greedyTerm_lt_succ h k))]

theorem greedyTerm_succ_le {h : ℕ} (hh : 0 < h) (k : ℕ) :
    greedyTerm h (k+1) ≤ h*greedyTerm h k + 1 := by
  apply (greedyTerm_spec h k).2.2
  · change greedyTerm h k < _
    have := Nat.mul_le_mul_right (greedyTerm h k) (show 1 ≤ h from hh)
    simpa using Nat.lt_succ_of_le this
  · apply isBh_cons_of_large (greedyPrefix_isBh h k)
    rw [largest_greedyPrefix]; omega

/-- A uniform growth bound, with one unit of slack to close the induction. -/
theorem greedyTerm_pow_bound {h : ℕ} (hh : 2 ≤ h) (k : ℕ) :
    greedyTerm h (k+1) + 1 ≤ 2*h^k := by
  induction k with
  | zero =>
    have first := greedyNext_unique (greedyTerm_spec h 0) (greedy_first h)
    change greedyTerm h 1 = 1 at first
    change greedyTerm h 1 + 1 ≤ 2*1
    rw [first]
  | succ k ih =>
    have step := greedyTerm_succ_le (by omega : 0 < h) (k+1)
    have mul := Nat.mul_le_mul_left h ih
    rw [Nat.mul_add, Nat.mul_one] at mul
    rw [Nat.pow_succ]
    have commute : h * (2 * h ^ k) = 2 * (h ^ k * h) := by
      ac_rfl
    omega

@[simp] theorem greedyTerm_zero (h : ℕ) : greedyTerm h 0 = 0 := rfl

@[simp] theorem greedyTerm_one (h : ℕ) : greedyTerm h 1 = 1 :=
  greedyNext_unique (greedyTerm_spec h 0) (greedy_first h)

@[simp] theorem greedyTerm_two {h : ℕ} (hh : 0 < h) : greedyTerm h 2 = h+1 := by
  apply greedyNext_unique (greedyTerm_spec h 1)
  rw [show greedyPrefix h 1 = [1] by rw [greedyPrefix_succ h 0]; simp]
  exact greedy_second hh

theorem greedyTerm_three {h : ℕ} (hh : 0 < h) : greedyTerm h 3 = h^2+h+1 := by
  have e : greedyPrefix h 2 = [h+1,1] := by
    rw [greedyPrefix_succ h 1, greedyPrefix_succ h 0]
    simp [hh]
  have spec := greedyTerm_spec h 2
  rw [e] at spec
  exact (greedyNext_unique spec (greedy_third hh)).trans (by simp [Nat.mul_add, Nat.pow_succ])

#print axioms greedyPrefix_get
#print axioms collision_greedyPrefix_iff
#print axioms countsOfVector_surjective
#print axioms size_countsOfVector
#print axioms weight_countsOfVector
#print axioms largest_greedyPrefix
#print axioms greedyTerm_succ_le
#print axioms greedyTerm_pow_bound
#print axioms not_isBh_cons_iff
#print axioms collision_mul_le
#print axioms greedyPrefix_isBh
#print axioms greedyTerm_spec
#print axioms greedyTerm_one
#print axioms greedyTerm_two
#print axioms greedyTerm_three

#print axioms weight_le_size_mul_largest
#print axioms isBh_cons_of_large
#print axioms exists_greedyNext
#print axioms greedyNext_unique
#print axioms greedy_first
#print axioms greedy_second
#print axioms greedy_third

end OBryantNathansonBh

namespace OBryantNathansonBh

/-- At a positive summand choose a residual budget, then fill the suffix. -/
private def Budget : (k h : ℕ) → Type
  | 0, _ => Unit
  | k+1, h => (j : Fin (h+1)) × Budget k j.val

private instance budgetFintype : (k h : ℕ) → Fintype (Budget k h)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | k+1, h => by
    letI (j : Fin (h+1)) : Fintype (Budget k j.val) := budgetFintype k j.val
    exact inferInstanceAs (Fintype ((j : Fin (h+1)) × Budget k j.val))

private theorem budget_card (k h : ℕ) :
    Fintype.card (Budget k h) = (h+k).choose k := by
  induction k generalizing h with
  | zero =>
    simp only [Nat.choose_zero_right]
    rfl
  | succ k ih =>
    change Fintype.card ((j : Fin (h+1)) × Budget k j.val) = _
    rw [Fintype.card_sigma]
    simp only [ih]
    rw [Fin.sum_univ_eq_sum_range (fun i => (i+k).choose k)]
    simpa [Nat.add_assoc] using Nat.sum_range_add_choose h k

private def budgetCounts : (ws : List ℕ) → (h : ℕ) → Budget ws.length h → Counts ws
  | [], _, _ => ()
  | _ :: ws, h, ⟨j, b⟩ => (h - j.val, budgetCounts ws j.val b)

private theorem budget_size (ws : List ℕ) (h : ℕ) (b : Budget ws.length h) :
    size ws (budgetCounts ws h b) ≤ h := by
  induction ws generalizing h with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    obtain ⟨j,b⟩ := b
    change h - j.val + size ws (budgetCounts ws j.val b) ≤ h
    have := ih j.val b
    have := j.isLt
    omega

private theorem budget_inj (ws : List ℕ) (h : ℕ) :
    Function.Injective (budgetCounts ws h) := by
  induction ws generalizing h with
  | nil => rintro ⟨⟩ ⟨⟩ _; rfl
  | cons w ws ih =>
    rintro ⟨a,u⟩ ⟨b,v⟩ he
    change (h-a.val, budgetCounts ws a.val u) = (h-b.val, budgetCounts ws b.val v) at he
    have hab := congrArg Prod.fst he
    simp only at hab
    have e : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
    subst b
    congr
    exact ih _ (congrArg Prod.snd he)

/-- Padded multisets inject into the interval of attainable integer weights. -/
theorem stars_and_bars_bound {ws : List ℕ} {h : ℕ} (hb : IsBh h ws) :
    (h+ws.length).choose ws.length ≤ h * largest ws + 1 := by
  let repr (b : Budget ws.length h) : Fin (h * largest ws + 1) :=
    ⟨weight ws (budgetCounts ws h b), Nat.lt_succ_of_le
      ((weight_le_size_mul_largest ..).trans
        (Nat.mul_le_mul_right _ (budget_size ws h b)))⟩
  have hi : Function.Injective repr := by
    intro a b he
    exact budget_inj ws h (hb _ _ (budget_size ..) (budget_size ..) (congrArg Fin.val he))
  simpa [budget_card] using Fintype.card_le_of_injective repr hi

private theorem factorial_add_power (h k : ℕ) :
    (k+1).factorial + h^(k+1) ≤ (h+1).ascFactorial (k+1) := by
  induction k with
  | zero => simp [Nat.ascFactorial_succ, Nat.add_comm]
  | succ k ih =>
    rw [Nat.ascFactorial_succ, Nat.factorial_succ (k+1), pow_succ h (k+1)]
    calc
      _ ≤ (h + 1 + (k+1)) * ((k+1).factorial + h^(k+1)) := by
        rw [Nat.mul_add]
        apply Nat.add_le_add
        · exact Nat.mul_le_mul_right _ (by omega)
        · rw [Nat.mul_comm (h^_)]
          exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ ih

/-- For a list of length k+1, its maximum is at least h^k divided by (k+1)!. -/
theorem admissible_lower {ws : List ℕ} {h k : ℕ} (hh : 0 < h)
    (hlen : ws.length = k+1) (hb : IsBh h ws) :
    h^k ≤ (k+1).factorial * largest ws := by
  have lo := factorial_add_power h k
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at lo
  have hi := stars_and_bars_bound hb
  rw [hlen] at hi
  have hprod := lo.trans (Nat.mul_le_mul_left _ hi)
  rw [Nat.mul_add, Nat.mul_one, pow_succ] at hprod
  have hc : h^k * h ≤ ((k+1).factorial * largest ws) * h := by
    rw [Nat.mul_right_comm, Nat.mul_assoc]
    omega
  exact Nat.le_of_mul_le_mul_right hc hh

theorem greedyTerm_lower {h k : ℕ} (hh : 0 < h) :
    h^k ≤ (k+1).factorial * greedyTerm h (k+1) := by
  simpa [largest_greedyPrefix] using admissible_lower hh (greedyPrefix_length h (k+1))
    (greedyPrefix_isBh h (k+1))

/-- Every admissible extension above the current maximum satisfies the same cut. -/
theorem candidate_lower {h k x : ℕ} (hh : 0 < h) (hx : greedyTerm h k ≤ x)
    (hb : IsBh h (x :: greedyPrefix h k)) : h^k ≤ (k+1).factorial * x := by
  have hlen : (x :: greedyPrefix h k).length = k+1 := by simp [greedyPrefix_length]
  have he : largest (x :: greedyPrefix h k) = x := by
    change max x (largest (greedyPrefix h k)) = x
    rw [largest_greedyPrefix, max_eq_left hx]
  simpa [he] using admissible_lower hh hlen hb

/-- Only boundedly many copies of a candidate can occur after cancellation. -/
theorem collision_copy_cap {h k x q : ℕ} (hh : 2 ≤ h)
    (cut : h^(k+1) ≤ (k+2).factorial * x)
    (hc : Collision h (greedyPrefix h (k+1)) x q) :
    q ≤ 2 * (k+2).factorial := by
  have x_pos : 0 < x := by
    by_contra! hx
    simp [Nat.eq_zero_of_le_zero hx] at cut
    omega
  have hc' := collision_mul_le hc
  rw [largest_greedyPrefix] at hc'
  have hg := greedyTerm_pow_bound hh k
  have hp : h * greedyTerm h (k+1) ≤ 2 * h^(k+1) := by
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm (2 * _)]
    exact Nat.mul_le_mul_left _ (by omega)
  have bound := (hc'.trans hp).trans (Nat.mul_le_mul_left 2 cut)
  rw [← Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_right bound x_pos

/-- A candidate in the cut fails precisely when a bounded copy count witnesses a collision. -/
theorem bounded_collision_iff {h k x : ℕ} (hh : 2 ≤ h)
    (cut : h^(k+1) ≤ (k+2).factorial * x) :
    ¬IsBh h (x :: greedyPrefix h (k+1)) ↔
      ∃ q ≤ 2 * (k+2).factorial, Collision h (greedyPrefix h (k+1)) x q := by
  rw [not_isBh_cons_iff (greedyPrefix_isBh h (k+1))]
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q, collision_copy_cap hh cut hq, hq⟩
  · rintro ⟨q, _, hq⟩
    exact ⟨q, hq⟩

#print axioms stars_and_bars_bound
#print axioms admissible_lower
#print axioms candidate_lower
#print axioms greedyTerm_lower
#print axioms collision_copy_cap
#print axioms bounded_collision_iff

end OBryantNathansonBh

namespace OBryantNathansonBh

/-- Signed coefficients with separate budgets for each side of a one-copy collision. -/
private def SignedRep (h B C y : ℤ) : Prop :=
  ∃ c j d : ℤ, max c 0 + max j 0 + max d 0 ≤ h ∧
    max (-c) 0 + max (-j) 0 + max (-d) 0 ≤ h-1 ∧ y = c*C+j*B+d

private def low (h B C c j : ℤ) := c*C+j*B+1-h+max (-j) 0
private def high (h B C c j : ℤ) := c*C+j*B+h-c-max j 0

private theorem one_column {h B C c j y : ℤ} (hc : 0 ≤ c)
    (hj : max (-j) 0 ≤ h-1) (hcj : c+max j 0 ≤ h)
    (hy : low h B C c j ≤ y) (hy' : y ≤ high h B C c j) : SignedRep h B C y := by
  refine ⟨c, j, y-(c*C+j*B), ?_, ?_, by ring⟩ <;> unfold low at hy <;>
    unfold high at hy' <;> omega

/-- Glue adjacent integer intervals without assuming their endpoints are increasing. -/
private theorem glue {lo j y : ℤ} (L U : ℤ → ℤ) (P : ℤ → Prop) (hj : lo ≤ j)
    (fill : ∀ i, lo ≤ i → i ≤ j → ∀ y, L i ≤ y → y ≤ U i → P y)
    (overlap : ∀ i, lo < i → i ≤ j → L i ≤ U (i-1)+1)
    (hl : L lo ≤ y) (hu : y ≤ U j) : P y := by
  by_cases e : lo = j
  · subst j; exact fill lo (by omega) (by omega) y hl hu
  · by_cases small : y ≤ U (j-1)
    · exact glue L U P (j := j-1) (by omega)
        (fun i hi hi' => fill i hi (by omega))
        (fun i hi hi' => overlap i hi (by omega)) hl small
    · exact fill j hj (by omega) y (by have := overlap j (by omega) (by omega); omega) hu
termination_by (j-lo).toNat
decreasing_by omega

private theorem layer {h c C y : ℤ} (hh : 1 ≤ h) (hc : 0 ≤ c) (hch : c ≤ h)
    (hc2 : 2*c ≤ h+1)
    (hl : low h (h+1) C c (min (1-c) 0) ≤ y)
    (hu : y ≤ high h (h+1) C c (h-c)) : SignedRep h (h+1) C y := by
  apply glue (lo := min (1-c) 0) (j := h-c)
      (low h (h+1) C c) (high h (h+1) C c) _ (by omega) _ _ hl hu
  · intro j hj hj' y' h1 h2
    exact one_column hc (by omega) (by omega) h1 h2
  · intro j hj hj'
    unfold low high
    rw [Int.sub_mul]
    simp only [Int.one_mul]
    omega

private theorem fourth_coverage {h a b y : ℤ} (hh : 1 ≤ h) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : h = a+b) (hab : a ≤ b) (hba : b ≤ a+1)
    (hy : 0 ≤ y)
    (hy' : y < (b+1)*(h*(h+1)+1)-b*(h+1)+a) :
    SignedRep h (h+1) (h*(h+1)+1) y := by
  let B := h+1
  let C := h*B+1
  let L := fun c : ℤ => low h B C c (min (1-c) 0)
  let U := fun c : ℤ => high h B C c (h-c)
  have hend (c : ℤ) (hc : c ≤ h) : U c = c*C+(h-c)*B := by
    simp [U, high, max_eq_left (show 0 ≤ h-c by omega)]
  have ov (c : ℤ) (hc : 0 < c) (cl : c ≤ h) : L c ≤ U (c-1)+1 := by
    rw [hend _ (by omega)]
    dsimp [L, low]
    rw [min_eq_left (by omega : 1-c ≤ 0), max_eq_left (by omega : 0 ≤ -(1-c))]
    dsimp [C,B]
    nlinarith
  by_cases lim : y ≤ U b
  · apply glue L U (SignedRep h B C) (lo := 0) (j := b) (by omega) _ _
        (by simp [L, low]; omega) lim
    · intro c hc hc' z hz hz'
      exact layer hh hc (by omega) (by omega) hz hz'
    · intro c hc hc'; exact ov c hc (by omega)
  · have ub := hend b (by omega)
    change y < (b+1)*C-b*B+a at hy'
    have hac : 1 ≤ a := by
      by_contra! bad
      have az : a=0 := by omega
      have hb1 : b=1 := by omega
      have hz : h=1 := by omega
      subst a; subst b; subst h
      norm_num [U,high,B,C] at lim hy'
      omega
    apply one_column (c := b+1) (j := -b) (by omega) (by omega) (by omega)
    · unfold low
      rw [neg_neg, max_eq_left hb]
      have step := ov (b+1) (by omega) (by omega)
      have hlow : L (b+1) = (b+1)*C + -b*B +1-h+b := by
        dsimp [L,low]
        rw [show 1-(b+1) = -b by ring, min_eq_left (by omega : -b ≤ 0), neg_neg, max_eq_left hb]
      rw [hlow, show b+1-1 = b by ring] at step
      change (b+1)*C + -b*B +1-h+b ≤ y
      omega
    · unfold high
      rw [max_eq_right (by omega : -b ≤ 0)]
      nlinarith

private theorem fourth_no_one {h a b : ℤ} (hh : 1 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : h = a+b) (hab : a ≤ b) (hba : b ≤ a+1) :
    ¬SignedRep h (h+1) (h*(h+1)+1) ((b+1)*(h*(h+1)+1)-b*(h+1)+a) := by
  let B := h+1
  let C := h*B+1
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hC : B ≤ C := by dsimp [C]; nlinarith [mul_nonneg (by omega : 0 ≤ h-1) (by omega : 0 ≤ B)]
  rintro ⟨c,j,d,hpos,hneg,e⟩
  change (b+1)*C-b*B+a = c*C+j*B+d at e
  have hc : c = b+1 := by
    by_cases lowC : c ≤ b
    · have v1 := mul_le_mul_of_nonneg_right (show c ≤ max c 0 by omega) (show 0 ≤ C by omega)
      have v2 := mul_le_mul_of_nonneg_right (show j ≤ max j 0 by omega) (show 0 ≤ B by omega)
      have v3 : d ≤ max d 0 * B := by
        have := mul_le_mul_of_nonneg_left hB (show 0 ≤ max d 0 by omega)
        have hd : d ≤ max d 0 := by omega
        simpa using le_trans hd (by simpa using this : max d 0 ≤ max d 0 * B)
      have v4 := mul_le_mul_of_nonneg_right hpos (show 0 ≤ B by omega)
      have v5 := mul_le_mul_of_nonneg_right (show max c 0 ≤ b by omega) (show 0 ≤ C-B by omega)
      dsimp [C, B] at e v1 v2 v3 v4 v5
      nlinarith
    · by_contra! bad
      have highC : b+2 ≤ c := by omega
      have v1 := mul_le_mul_of_nonneg_right highC (show 0 ≤ C by omega)
      have v2 := mul_le_mul_of_nonneg_right (show -j ≤ max (-j) 0 by omega) (show 0 ≤ B by omega)
      have v3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ max (-d) 0 by omega)
      have v4 := mul_le_mul_of_nonneg_right hneg (show 0 ≤ B by omega)
      have hv : 0 ≤ max (-c) 0 * B := mul_nonneg (by omega) (by omega)
      have hd : -d ≤ max (-d) 0 := by omega
      dsimp [C,B] at e v1 v2 v3 v4 hv
      have := mul_nonneg hb (show 0 ≤ h+1 by omega)
      nlinarith
  rw [hc] at e hpos hneg
  have ed : (j+b)*B + d = a := by linarith
  have db : -(h-1) ≤ d ∧ d ≤ h := by omega
  have t0 : 0 ≤ j+b := by
    by_contra! bad
    have := mul_le_mul_of_nonneg_right (show j+b ≤ -1 by omega) (show 0 ≤ B by omega)
    dsimp [B] at ed this
    linarith
  have t1 : j+b ≤ 1 := by
    by_contra! bad
    have := mul_le_mul_of_nonneg_right (show 2 ≤ j+b by omega) (show 0 ≤ B by omega)
    dsimp [B] at ed this
    linarith
  rcases (show j+b = 0 ∨ j+b = 1 by omega) with eq|eq
  · rw [eq, zero_mul, zero_add] at ed
    omega
  · rw [eq, one_mul] at ed
    dsimp [B] at ed
    omega


private theorem signedRep_iff_collision_one {h B C x : ℕ} :
    SignedRep h B C x ↔ Collision h [C,B,1] x 1 := by
  constructor
  · rintro ⟨c,j,d,hp,hn,e⟩
    refine ⟨by decide, (c.toNat,j.toNat,d.toNat,()),
      ((-c).toNat,(-j).toNat,(-d).toNat,()), ?_, ?_, ?_⟩
    · simp [size]; omega
    · simp [size]; omega
    · simp [weight]
      have dec (v : ℤ) : (v.toNat : ℤ) - ((-v).toNat : ℤ) = v := by omega
      rw [← dec c, ← dec j, ← dec d] at e
      zify
      linarith
  · rintro ⟨_, ⟨c,j,d,⟨⟩⟩, ⟨c',j',d',⟨⟩⟩, hp, hn, e⟩
    simp [weight] at e
    simp [size] at hp hn
    refine ⟨(c : ℤ)-c', (j : ℤ)-j', (d : ℤ)-d', by omega, by omega, ?_⟩
    zify at e
    linarith

/-- The fourth positive term from Appendix A, in mixed-radix form. -/
theorem greedyTerm_four {h : ℕ} (hh : 0 < h) :
    greedyTerm h 4 = (h/2)*(h+1) + ((h+1)/2)*(h*(h+1)+1) + h/2+1 := by
  let B := h+1
  let C := h*B+1
  let a := h/2
  let b := (h+1)/2
  let D := a*B + b*C + a+1
  have splitH : h=a+b := by dsimp [a,b]; omega
  have hab : a ≤ b := by dsimp [a,b]; omega
  have hba : b ≤ a+1 := by dsimp [a,b]; omega
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hc : B ≤ C := by dsimp [C]; nlinarith [Nat.mul_le_mul_right B (show 1 ≤ h from hh)]
  have dd : (D : ℤ) = ((b:ℤ)+1)*C-(b:ℤ)*B+a := by
    dsimp [D,C]
    have hz : (h:ℤ) = a+b := by exact_mod_cast splitH
    rw [hz]; ring
  have pc : greedyPrefix h 3 = [C,B,1] := by
    rw [greedyPrefix_succ h 2, greedyPrefix_succ h 1, greedyPrefix_succ h 0]
    simp [greedyTerm_three hh, hh, B, C, pow_two, Nat.mul_add]
  have spec := greedyTerm_spec h 3
  rw [pc] at spec
  have pref := greedyPrefix_isBh h 3
  rw [pc] at pref
  have gh : IsGreedyNext h [C,B,1] D := by
    refine ⟨?_, ?_, ?_⟩
    · change C < D
      have := Nat.mul_le_mul_right C hb
      dsimp [D]; omega
    · by_contra inv
      obtain ⟨q,hq⟩ := (not_isBh_cons_iff pref).mp inv
      have cap := collision_mul_le hq
      have lm : largest [C,B,1]=C := by simp [largest, max_eq_left hc, B,C]
      rw [lm] at cap
      have qp := hq.1
      have q1 : q=1 := by
        by_contra! bad
        have lb := Nat.mul_le_mul_right D (show 2 ≤ q by omega)
        have bc := Nat.mul_le_mul_right C (show h ≤ 2*b by omega)
        have tri := le_trans lb (le_trans cap bc)
        dsimp [D] at tri
        nlinarith only [tri, Nat.zero_le (a*B), Nat.zero_le a]
      subst q
      have sig := signedRep_iff_collision_one.mpr hq
      rw [dd] at sig
      exact fourth_no_one (h := (h:ℤ)) (a := (a:ℤ)) (b := (b:ℤ)) (by omega) (by omega) (by omega)
        (by exact_mod_cast splitH) (by exact_mod_cast hab) (by exact_mod_cast hba)
        (by simpa [C,B] using sig)
    · intro y _ hy
      by_contra! bad
      have hy' : (y:ℤ) < (D:ℤ) := by exact_mod_cast bad
      rw [dd] at hy'
      have sig := fourth_coverage (h := (h:ℤ)) (a := (a:ℤ)) (b := (b:ℤ)) (y := (y:ℤ))
        (by omega) (by omega) (by omega) (by exact_mod_cast splitH)
        (by exact_mod_cast hab) (by exact_mod_cast hba) (by omega)
        (by simpa [C,B] using hy')
      have col : Collision h [C,B,1] y 1 := signedRep_iff_collision_one.mp (by simpa [C,B] using sig)
      exact (not_isBh_cons_iff pref).mpr ⟨1,col⟩ hy
  exact greedyNext_unique spec gh

/-- The two cubic residue polynomials, with denominators cleared. -/
theorem greedyTerm_four_parity {h : ℕ} (hh : 0 < h) :
    2 * greedyTerm h 4 =
      if h%2 = 0 then h^3+2*h^2+3*h+2 else (h+1)^3 := by
  rw [greedyTerm_four hh]
  split_ifs with he
  · let t := h/2
    have e : h = 2*t := by dsimp [t]; omega
    have e' : (h+1)/2 = t := by dsimp [t]; omega
    change 2 * (t*(h+1) + ((h+1)/2)*(h*(h+1)+1) + t+1) = _
    rw [e',e]; ring
  · let t := h/2
    have e : h = 2*t+1 := by dsimp [t]; omega
    have e' : (h+1)/2 = t+1 := by dsimp [t]; omega
    change 2 * (t*(h+1) + ((h+1)/2)*(h*(h+1)+1) + t+1) = _
    rw [e',e]; ring

#print axioms greedyTerm_four_parity
#print axioms greedyTerm_four

end OBryantNathansonBh

namespace SemilinearSelection

open Set Polynomial
open scoped Pointwise

/-- A linear subset of a single-valued graph lies on one affine line. -/
private theorem linear_polynomial (f : ℕ → ℕ) {s : Set (ℕ × ℕ)}
    (hs : IsLinearSet s) (hf : ∀ z ∈ s, z.2 = f z.1) :
    ∃ p : Polynomial ℚ, ∀ z ∈ s, (z.2 : ℚ) = p.eval (z.1 : ℚ) := by
  obtain ⟨a, P, _, rfl⟩ := isLinearSet_iff_exists_fg_eq_vadd.mp hs
  have hmem (u : ℕ × ℕ) (hu : u ∈ P) : a + u ∈ a +ᵥ (P : Set (ℕ × ℕ)) :=
    ⟨u, hu, rfl⟩
  have val (u : ℕ × ℕ) (hu : u ∈ P) : a.2 + u.2 = f (a.1 + u.1) := hf _ (hmem u hu)
  by_cases hx : ∃ u ∈ P, 0 < u.1
  · obtain ⟨u, hu, hp⟩ := hx
    refine ⟨C (a.2 : ℚ) + C ((u.2 : ℚ) / u.1) * (X - C (a.1 : ℚ)), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have h₁ := val (v.1 • u) (P.nsmul_mem hu v.1)
    have h₂ := val (u.1 • v) (P.nsmul_mem hv u.1)
    simp only [nsmul_eq_mul, Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast, Prod.snd_natCast, Nat.cast_id] at h₁ h₂
    rw [Nat.mul_comm v.1 u.1] at h₁
    have hcross : v.1 * u.2 = u.1 * v.2 := by omega
    have hq : (v.1 : ℚ) * u.2 = (u.1 : ℚ) * v.2 := by exact_mod_cast hcross
    have hn : (u.1 : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    change ((a.2 + v.2 : ℕ) : ℚ) = _
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, vadd_eq_add, Prod.fst_add,
      Nat.cast_add, add_sub_cancel_left]
    field_simp
    linear_combination -hq
  · refine ⟨C (f a.1 : ℚ), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hv₀ : v.1 = 0 := by by_contra! h; exact hx ⟨v, hv, by omega⟩
    have he := val v hv
    simpa [hv₀, vadd_eq_add] using congrArg (fun n : ℕ => (n : ℚ)) he

private theorem period_multiple {s : Set ℕ} {p H : ℕ}
    (h : ∀ x ≥ H, x ∈ s ↔ x+p ∈ s) (x : ℕ) (hx : x ≥ H) (d : ℕ) :
    x ∈ s ↔ x + p*d ∈ s := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.trans (h _ (by omega))

/-- Eventual residue-class polynomial expressions for a semilinear function graph. -/
theorem polynomial_on_residues (f : ℕ → ℕ)
    (hg : IsSemilinearSet {z : ℕ × ℕ | z.2 = f z.1}) :
    ∃ m > 0, ∃ H : ℕ, ∃ p : ℕ → Polynomial ℚ,
      ∀ x ≥ H, (f x : ℚ) = (p (x % m)).eval (x : ℚ) := by
  classical
  obtain ⟨S, hlin, hgraph⟩ := isSemilinearSet_iff.mp hg
  have cover (x : ℕ) : ∃ t ∈ S, (x, f x) ∈ t := by
    change (x, f x) ∈ ⋃₀ (S : Set (Set (ℕ × ℕ)))
    rw [← hgraph]
    rfl
  have graph (t : Set (ℕ × ℕ)) (ht : t ∈ S) : ∀ z ∈ t, z.2 = f z.1 := by
    intro z hz
    change z ∈ {z : ℕ × ℕ | z.2 = f z.1}
    rw [hgraph]
    exact Set.mem_sUnion_of_mem hz ht
  choose! q hq using fun t ht => linear_polynomial f (hlin t ht) (graph t ht)
  let dom (t : Set (ℕ × ℕ)) := Prod.fst '' t
  have data (t) (ht : t ∈ S) : ∃ b, ∃ d > 0,
      ∀ x ≥ b, x ∈ dom t ↔ x + d ∈ dom t :=
    Nat.isSemilinearSet_iff_ultimately_periodic.mp
      ((hlin t ht).image (AddMonoidHom.fst ℕ ℕ)).isSemilinearSet
  choose! b d hd hstep using data
  let M := S.lcm d
  let B := S.sup b
  have hm : 0 < M := by
    dsimp [M]
    grind [Finset.lcm_eq_zero_iff]
  have hB (t) (ht : t ∈ S) : b t ≤ B := Finset.le_sup ht
  have hperiod (t) (ht : t ∈ S) (x : ℕ) (hx : B ≤ x) (j : ℕ) :
      x ∈ dom t ↔ x + M*j ∈ dom t := by
    obtain ⟨l, hl⟩ : d t ∣ M := Finset.dvd_lcm ht
    rw [hl, Nat.mul_assoc]
    exact period_multiple (hstep t ht) x ((hB t ht).trans hx) _
  choose t ht hpt using fun r : ℕ => cover (r + M*B)
  refine ⟨M, hm, M*B, fun r => q (t r), ?_⟩
  intro x hx
  let r := x % M
  have hB' : B ≤ x / M := (Nat.le_div_iff_mul_le hm).mpr (by simpa [Nat.mul_comm] using hx)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hB'
  have he : x = (r + M*B) + M*j := by
    calc
      x = r + M*(x/M) := (Nat.mod_add_div x M).symm
      _ = _ := by rw [hj, Nat.mul_add]; omega
  have hbase : B ≤ r + M*B := by
    have := Nat.mul_le_mul_right B (show 1 ≤ M from hm)
    omega
  have hr : r + M*B ∈ dom (t r) := ⟨_, hpt r, rfl⟩
  have hdom := (hperiod (t r) (ht r) _ hbase j).mp hr
  rw [← he] at hdom
  obtain ⟨⟨x', y⟩, hy, he'⟩ := hdom
  change x' = x at he'
  subst x'
  have hy' := graph (t r) (ht r) (x,y) hy
  change y = f x at hy'
  subst y
  exact hq (t r) (ht r) _ hy

#print axioms polynomial_on_residues

end SemilinearSelection

namespace OBryantNathansonBh
namespace DigitArithmetic

open Set
open scoped Pointwise

/-- An integral affine form in the digits and the parameter. -/
inductive Form (ι : Type)
  | const (z : ℤ)
  | var (i : ι)
  | add (a b : Form ι)
  | neg (a : Form ι)
  | scale (z : ℤ) (a : Form ι)

variable {ι : Type}

def Form.val : Form ι → (ι → ℕ) → ℤ
  | .const z, _ => z
  | .var i, x => x i
  | .add a b, x => a.val x + b.val x
  | .neg a, x => -a.val x
  | .scale z a, x => z * a.val x

private theorem Form.affine (a : Form ι) :
    ∃ c : ℤ, ∃ l : (ι → ℕ) →+ ℤ, ∀ x, a.val x = c + l x := by
  induction a with
  | const z => exact ⟨z, 0, by simp [Form.val]⟩
  | var i => exact ⟨0, (Nat.castAddMonoidHom ℤ).comp (Pi.evalAddMonoidHom _ i), by simp [Form.val]⟩
  | add a b ha hb =>
    obtain ⟨c,l,hl⟩ := ha
    obtain ⟨d,m,hm⟩ := hb
    exact ⟨c+d,l+m,by intro x; simp [Form.val,hl,hm]; ring⟩
  | neg a ha =>
    obtain ⟨c,l,hl⟩ := ha
    exact ⟨-c,-l,by simp [Form.val,hl,neg_add_rev,add_comm]⟩
  | scale z a ha =>
    obtain ⟨c,l,hl⟩ := ha
    exact ⟨z*c,z • l,by simp [Form.val,hl,mul_add]⟩

private theorem Form.growth (a : Form ι) : ∃ C : ℤ, 0 ≤ C ∧
    ∀ (x : ι → ℕ) (t : ℤ), 1 ≤ t → (∀ i, (x i : ℤ) ≤ t) → |a.val x| ≤ C*t := by
  induction a with
  | const z =>
    exact ⟨|z|,abs_nonneg _,fun _ _ ht _ => by simpa [Form.val] using
      (mul_le_mul_of_nonneg_left ht (abs_nonneg z))⟩
  | var i => exact ⟨1, by decide, fun x t _ h => by simpa [Form.val] using h i⟩
  | add a b ha hb =>
    obtain ⟨c,hc,ha⟩ := ha
    obtain ⟨d,hd,hb⟩ := hb
    exact ⟨c+d,by omega,fun x t ht hx => (abs_add_le _ _).trans <| by
      rw [add_mul]; exact add_le_add (ha x t ht hx) (hb x t ht hx)⟩
  | neg a ha => simpa [Form.val] using ha
  | scale z a ha =>
    obtain ⟨c,hc,ha⟩ := ha
    refine ⟨|z| * c, mul_nonneg (abs_nonneg _) hc, fun x t ht hx => ?_⟩
    simpa [Form.val,abs_mul,mul_assoc] using
      mul_le_mul_of_nonneg_left (ha x t ht hx) (abs_nonneg z)

variable [Finite ι]

private theorem Form.semilinearLE (a b : Form ι) :
    IsSemilinearSet {x | a.val x ≤ b.val x} := by
  obtain ⟨c,l,hl⟩ := (Form.add b (.neg a)).affine
  have hcone : IsSemilinearSet (Set.Ici (-c) : Set ℤ) := by
    have hi := (IsSemilinearSet.univ (M := ℕ)).image (Nat.castAddMonoidHom ℤ)
    convert hi.vadd (-c) using 1
    ext x
    simp only [Set.mem_Ici, Set.mem_vadd_set, Set.mem_image, Set.mem_univ, true_and,
      Nat.coe_castAddMonoidHom, vadd_eq_add]
    constructor
    · intro hx
      exact ⟨(x+c).toNat, ⟨_,rfl⟩, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
    · rintro ⟨_, ⟨n,rfl⟩, rfl⟩
      omega
  convert hcone.preimage l using 1
  ext x
  have h := hl x
  simp only [Form.val] at h
  change a.val x ≤ b.val x ↔ -c ≤ l x
  omega

/-- Horner evaluation of integral affine columns from least to most significant. -/
def columns (i : ι) (x : ι → ℕ) : List (Form ι) → ℤ
  | [] => 0
  | a :: as => a.val x + x i * columns i x as

/-- On digit tuples bounded by their base coordinate, a polynomial-column inequality
defines an ordinary semilinear set. The proof enumerates the bounded signed carries. -/
theorem semilinear_columns (i : ι) (S : Set (ι → ℕ)) (hs : IsSemilinearSet S)
    (base : ∀ x ∈ S, 1 ≤ x i) (bounded : ∀ x ∈ S, ∀ j, x j ≤ x i)
    (as : List (Form ι)) (carry : ℤ) :
    IsSemilinearSet {x ∈ S | 0 ≤ carry + columns i x as} := by
  induction as generalizing carry with
  | nil =>
    by_cases h : 0 ≤ carry
    · simpa [columns,h] using hs
    · simp [columns,h]
  | cons a as ih =>
    let b := Form.add (.const carry) a
    obtain ⟨C,hC,hbound⟩ := b.growth
    have region (d : ℤ) : IsSemilinearSet
        {x ∈ S | (.scale d (.var i) : Form ι).val x ≤ b.val x ∧
          ¬ (.scale (d+1) (.var i) : Form ι).val x ≤ b.val x} :=
      hs.inter ((Form.semilinearLE _ _).inter (Form.semilinearLE _ _).compl)
    have semi := IsSemilinearSet.biUnion_finset (s := Finset.Icc (-C) C)
      (t := fun d => {x ∈ S | (.scale d (.var i) : Form ι).val x ≤ b.val x ∧
          ¬ (.scale (d+1) (.var i) : Form ι).val x ≤ b.val x} ∩
          {x ∈ S | 0 ≤ d + columns i x as})
      (fun d _ => (region d).inter (ih d))
    convert semi using 1
    ext x
    simp only [Set.mem_sep_iff, Set.mem_iUnion, Finset.mem_Icc, Set.mem_inter_iff,
      Form.val,not_le]
    constructor
    · rintro ⟨hx,h⟩
      let t : ℤ := x i
      have ht : 0 < t := by dsimp [t]; exact_mod_cast (show 0 < x i from base x hx)
      have hb := abs_le.mp (hbound x t ht (fun j => by dsimp [t]; exact_mod_cast bounded x hx j))
      let v := b.val x
      have hd : v/t * t ≤ v := Int.ediv_mul_le v ht.ne'
      have hu : v < (v/t+1)*t := Int.lt_ediv_add_one_mul_self v ht
      have hc₁ : -C ≤ v/t := (Int.le_ediv_iff_mul_le ht).2 (by
        simpa [v,neg_mul] using hb.1)
      have hc₂ : v/t ≤ C := by
        have hlt : v < (C+1)*t := by dsimp [v]; nlinarith [hb.2]
        have := (Int.ediv_lt_iff_lt_mul ht).2 hlt
        omega
      refine ⟨v/t, ⟨hc₁,hc₂⟩, ⟨hx,hd,hu⟩, hx, ?_⟩
      change 0 ≤ carry + (a.val x + t * columns i x as) at h
      have hv : v = carry + a.val x := rfl
      by_contra! bad
      have hprod := mul_le_mul_of_nonneg_right (show v/t+1 ≤ -columns i x as by omega) ht.le
      nlinarith
    · rintro ⟨d, _, ⟨hx,hd,_⟩, _, h⟩
      refine ⟨hx, ?_⟩
      change 0 ≤ carry + (a.val x + (x i : ℤ) * columns i x as)
      change d * (x i : ℤ) ≤ carry + a.val x at hd
      have := mul_nonneg h (Int.natCast_nonneg (x i))
      nlinarith

end DigitArithmetic
end OBryantNathansonBh

namespace OBryantNathansonBh.DigitArithmetic

open Set Polynomial

variable {ι : Type} {i : ι}

private def plusCols : List (Form ι) → List (Form ι) → List (Form ι)
  | [], b => b
  | a, [] => a
  | a::as, b::bs => Form.add a b :: plusCols as bs

private theorem val_plus (i : ι) (x : ι → ℕ) (a b : List (Form ι)) :
    columns i x (plusCols a b) = columns i x a + columns i x b := by
  induction a generalizing b with
  | nil => simp [plusCols,columns]
  | cons a as ih =>
    cases b with
    | nil => simp [plusCols,columns]
    | cons b bs => simp [plusCols, columns, Form.val, ih]; ring

private theorem val_scale (i : ι) (x : ι → ℕ) (z : ℤ) (a : List (Form ι)) :
    columns i x (a.map (.scale z)) = z * columns i x a := by
  induction a with
  | nil => simp [columns]
  | cons a as ih => simp [columns, Form.val, ih]; ring

/-- A polynomial in the base whose coefficients are rational affine forms in the tuple. -/
def Represented (i : ι) (f : (ι → ℕ) → ℚ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ as : List (Form ι), ∀ x, d * f x = (columns i x as : ℚ)

theorem Represented.ofForm (a : Form ι) : Represented i (fun x => (a.val x : ℚ)) :=
  ⟨1, by decide,[a], by simp [columns]⟩

theorem Represented.const (c : ℚ) : Represented i (fun _ => c) := by
  refine ⟨c.den,c.den_pos,[.const c.num],?_⟩
  intro x
  simp [columns,Form.val,Rat.den_mul_eq_num]

theorem Represented.coord (j : ι) : Represented i (fun x => (x j : ℚ)) := by
  simpa [Form.val] using (Represented.ofForm (i := i) (.var j))

theorem Represented.add {f g : (ι → ℕ) → ℚ} (hf : Represented i f) (hg : Represented i g) :
    Represented i (fun x => f x + g x) := by
  obtain ⟨d,hd,a,ha⟩ := hf
  obtain ⟨e,he,b,hb⟩ := hg
  refine ⟨d*e,Nat.mul_pos hd he,plusCols (a.map (.scale e)) (b.map (.scale d)),?_⟩
  intro x
  rw [val_plus,val_scale,val_scale]
  push_cast
  linear_combination (e : ℚ) * ha x + (d : ℚ) * hb x

theorem Represented.scale {f : (ι → ℕ) → ℚ} (c : ℚ) (hf : Represented i f) :
    Represented i (fun x => c*f x) := by
  obtain ⟨d,hd,a,ha⟩ := hf
  refine ⟨c.den*d,Nat.mul_pos c.den_pos hd,a.map (.scale c.num),?_⟩
  intro x
  rw [val_scale]
  push_cast
  rw [← ha x, ← Rat.den_mul_eq_num c]
  ring

theorem Represented.sub {f g : (ι → ℕ) → ℚ} (hf : Represented i f) (hg : Represented i g) :
    Represented i (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Represented.baseMul {f : (ι → ℕ) → ℚ} (hf : Represented i f) :
    Represented i (fun x => (x i : ℚ)*f x) := by
  obtain ⟨d,hd,a,ha⟩ := hf
  refine ⟨d,hd,(.const 0)::a,?_⟩
  intro x
  simp only [columns,Form.val,zero_add,Int.cast_mul,Int.cast_natCast]
  rw [← ha x]
  ring

theorem Represented.polyMul {f : (ι → ℕ) → ℚ} (hf : Represented i f) (p : ℚ[X]) :
    Represented i (fun x => p.eval (x i : ℚ)*f x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [add_mul] using hp.add hq
  | monomial n a =>
    induction n with
    | zero => simpa using hf.scale a
    | succ n ih =>
      simp only [Polynomial.eval_monomial] at ih ⊢
      convert ih.baseMul using 2 with x
      rw [pow_succ]
      ring

theorem Represented.sum {κ : Type} (s : Finset κ) (f : κ → (ι → ℕ) → ℚ)
    (hf : ∀ j ∈ s, Represented i (f j)) : Represented i (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Represented.const (i := i) 0)
  | insert j s hj ih =>
    simpa [hj] using (hf j (by simp)).add (ih (fun a ha => hf a (by simp [ha])))

theorem Represented.semilinear_le [Finite ι] {f g : (ι → ℕ) → ℚ}
    (hf : Represented i f) (hg : Represented i g)
    (S : Set (ι → ℕ)) (hs : IsSemilinearSet S)
    (base : ∀ x ∈ S, 1 ≤ x i) (bounded : ∀ x ∈ S, ∀ j, x j ≤ x i) :
    IsSemilinearSet {x ∈ S | f x ≤ g x} := by
  obtain ⟨d,hd,a,ha⟩ := hg.sub hf
  convert semilinear_columns i S hs base bounded a 0 using 1
  ext x
  simp only [Set.mem_sep_iff,zero_add,and_congr_right_iff]
  intro _
  have he := ha x
  have hpos : 0 < (d : ℚ) := by exact_mod_cast hd
  have eqv : (0:ℚ) ≤ (columns i x a : ℚ) ↔ 0 ≤ columns i x a := by exact_mod_cast Iff.rfl
  rw [← eqv, ← he]
  exact sub_nonneg.symm.trans (mul_nonneg_iff_of_pos_left hpos).symm

#print axioms semilinear_columns
#print axioms Represented.semilinear_le

end OBryantNathansonBh.DigitArithmetic
namespace OBryantNathansonBh
open Set Polynomial

/-- Rational residue polynomials with a common eventual threshold. -/
def EventuallyQP (f : ℕ → ℚ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∃ H : ℕ, ∃ p : ℕ → ℚ[X],
    ∀ h ≥ H, f h = (p (h % M)).eval (h : ℚ)

namespace DigitArithmetic

variable {ι : Type} {i : ι}

/-- A finite cover on which each expression has one column representation. -/
def PieceRep (i : ι) (f : (ι → ℕ) → ℚ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (s : κ → Set (ι → ℕ)),
    (∀ x, ∃ j, x ∈ s j) ∧ ∀ j, IsSemilinearSet (s j) ∧
      ∃ g, Represented i g ∧ ∀ x ∈ s j, f x = g x

theorem Represented.piece [Finite ι] {f : (ι → ℕ) → ℚ} (hf : Represented i f) : PieceRep i f :=
  ⟨Unit,inferInstance,fun _ => Set.univ,fun _ => ⟨(),Set.mem_univ _⟩,
    fun _ => ⟨.univ,f,hf,fun _ _ => rfl⟩⟩

theorem PieceRep.add [Finite ι] {f g : (ι → ℕ) → ℚ} (hf : PieceRep i f) (hg : PieceRep i g) :
    PieceRep i (fun x => f x + g x) := by
  obtain ⟨κ,_,s,sc,sp⟩ := hf
  obtain ⟨κ₂,_,t,tc,tp⟩ := hg
  refine ⟨κ × κ₂,inferInstance,fun ab => s ab.1 ∩ t ab.2,?_,?_⟩
  · intro x; obtain ⟨a,ha⟩ := sc x; obtain ⟨b,hb⟩ := tc x; exact ⟨(a,b),ha,hb⟩
  · rintro ⟨a,b⟩
    obtain ⟨hs,u,hu,eu⟩ := sp a
    obtain ⟨ht,v,hv,ev⟩ := tp b
    exact ⟨hs.inter ht,_,hu.add hv,fun x hx => congrArg₂ (· + ·) (eu x hx.1) (ev x hx.2)⟩

theorem PieceRep.neg {f : (ι → ℕ) → ℚ} (hf : PieceRep i f) : PieceRep i (fun x => -f x) := by
  obtain ⟨κ,_,s,hc,hp⟩ := hf
  refine ⟨κ,inferInstance,s,hc,fun a => ?_⟩
  obtain ⟨hs,u,hu,eu⟩ := hp a
  exact ⟨hs,fun x => -1*u x,hu.scale (-1),fun x hx => by simp [eu x hx]⟩

theorem PieceRep.sum [Finite ι] {κ : Type} (s : Finset κ) (f : κ → (ι → ℕ) → ℚ)
    (hf : ∀ j ∈ s, PieceRep i (f j)) : PieceRep i (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Represented.const (i := i) 0).piece
  | insert j s hj ih =>
    simpa [hj] using (hf j (by simp)).add (ih (fun a ha => hf a (by simp [ha])))

theorem piece_qp_mul [Finite ι] {f : ℕ → ℚ} (hf : EventuallyQP f)
    {g : (ι → ℕ) → ℚ} (hg : Represented i g) :
    PieceRep i (fun x => f (x i) * g x) := by
  classical
  obtain ⟨m,hm,H,P,he⟩ := hf
  let s : Fin H ⊕ Fin m → Set ℕ := Sum.elim (fun n => {n.val})
    (fun r => {n | H ≤ n ∧ n % m = r.val})
  refine ⟨Fin H ⊕ Fin m,inferInstance,fun a => (Pi.evalAddMonoidHom (fun _ : ι => ℕ) i) ⁻¹' s a,?_,?_⟩
  · intro x
    by_cases hx : x i < H
    · exact ⟨.inl ⟨_,hx⟩, rfl⟩
    · exact ⟨.inr ⟨_,Nat.mod_lt _ hm⟩, Nat.le_of_not_gt hx,rfl⟩
  · intro a
    have hs : IsSemilinearSet (s a) := by
      cases a with
      | inl n => exact .singleton _
      | inr r =>
        apply Nat.isSemilinearSet_iff_ultimately_periodic.mpr
        exact ⟨H,m,hm,fun n hn => by simp [s, hn, Nat.le_add_right_of_le hn]⟩
    refine ⟨hs.preimage _,?_⟩
    cases a with
    | inl n =>
      exact ⟨_,hg.scale (f n),fun x hx => by
        change x i = n.val at hx
        change f (x i) * g x = f n * g x
        rw [hx]⟩
    | inr r =>
      refine ⟨_,hg.polyMul (P r),fun x hx => ?_⟩
      change H ≤ x i ∧ x i % m = r.val at hx
      change f (x i) * g x = _
      rw [he _ hx.1,hx.2]

/-- Coordinates other than the positive base range from zero through the base. -/
def Box (i : ι) : Set (ι → ℕ) := {x | 1 ≤ x i ∧ ∀ j, x j ≤ x i}

theorem box_semilinear [Finite ι] (i : ι) : IsSemilinearSet (Box i) := by
  have h1 := Form.semilinearLE (.const 1) (.var i)
  have h2 := IsSemilinearSet.iInter (fun j : ι => Form.semilinearLE (.var j) (.var i))
  convert h1.inter h2 using 1
  ext x
  simp [Box, Form.val]

/-- A relation on digit tuples, with all quantifiers restricted to bounded coordinates. -/
def Regular (i : ι) (p : (ι → ℕ) → Prop) : Prop := IsSemilinearSet {x ∈ Box i | p x}

theorem regular_le [Finite ι] {f g : (ι → ℕ) → ℚ} (hf : PieceRep i f) (hg : PieceRep i g) :
    Regular i (fun x => f x ≤ g x) := by
  obtain ⟨κ,_,s,hc,hp⟩ := hg.add hf.neg
  have hs : ∀ j, IsSemilinearSet {x ∈ Box i ∩ s j | 0 ≤ g x + -f x} := by
    intro j
    obtain ⟨hs,u,hu,he⟩ := hp j
    convert (Represented.const (i := i) 0).semilinear_le hu _ ((box_semilinear i).inter hs)
      (fun _ hx => hx.1.1) (fun _ hx => hx.1.2) using 1
    ext x; exact and_congr_right fun hx => by rw [show g x + -f x = u x from he x hx.2]
  unfold Regular
  convert IsSemilinearSet.iUnion hs using 1
  ext x
  simp only [Set.mem_sep_iff,Set.mem_iUnion,Set.mem_inter_iff]
  constructor
  · rintro ⟨hx,hfg⟩
    obtain ⟨j,hj⟩ := hc x
    exact ⟨j,⟨hx,hj⟩,by linarith⟩
  · rintro ⟨_,⟨hx,_⟩,h⟩; exact ⟨hx,by linarith⟩

theorem Regular.and {p q : (ι → ℕ) → Prop} (hp : Regular i p) (hq : Regular i q) :
    Regular i (fun x => p x ∧ q x) := by
  unfold Regular at *
  convert hp.inter hq using 1
  ext x; simp

theorem Regular.not [Finite ι] {p : (ι → ℕ) → Prop} (hp : Regular i p) :
    Regular i (fun x => ¬p x) := by
  unfold Regular at *
  convert (box_semilinear i).sdiff hp using 1
  ext x; simp

theorem Regular.exFinite {κ : Type} [Finite κ] {p : κ → (ι → ℕ) → Prop}
    (hp : ∀ j, Regular i (p j)) : Regular i (fun x => ∃ j, p j x) := by
  unfold Regular at *
  convert IsSemilinearSet.iUnion hp using 1
  ext x; simp

theorem Regular.exVec {κ : Type} {p : (ι → ℕ) → (κ → ℕ) → Prop}
    (hp : Regular (Sum.inl i) (fun z : ι ⊕ κ → ℕ => p (z ∘ Sum.inl) (z ∘ Sum.inr))) :
    Regular i (fun x => ∃ y, (∀ j, y j ≤ x i) ∧ p x y) := by
  unfold Regular at *
  convert hp.proj using 1
  ext x
  simp only [Box,Set.mem_ofPred_eq,Function.comp_def]
  constructor
  · rintro ⟨⟨h,hx⟩,y,hy,hp⟩
    refine ⟨y, ⟨h, ?_⟩, hp⟩
    rintro (a | b)
    · exact hx a
    · exact hy b
  · rintro ⟨y,⟨h,hy⟩,hp⟩
    exact ⟨⟨h,fun j => hy (.inl j)⟩,y,fun j => hy (.inr j),hp⟩

end DigitArithmetic
end OBryantNathansonBh
namespace OBryantNathansonBh.DigitArithmetic
open Set Polynomial

variable {ι : Type} [Finite ι] {i : ι}

abbrev NatExpr (i : ι) (f : (ι → ℕ) → ℕ) := PieceRep i (fun x => (f x : ℚ))

private theorem nconst (n : ℕ) : NatExpr i (fun _ => n) := (Represented.const _).piece
private theorem ncoord (j : ι) : NatExpr i (fun x => x j) := (Represented.coord j).piece

private theorem nadd {f g : (ι → ℕ) → ℕ} (hf : NatExpr i f) (hg : NatExpr i g) :
    NatExpr i (fun x => f x + g x) := by simpa [NatExpr] using hf.add hg

private theorem nscale (n : ℕ) {f : (ι → ℕ) → ℕ} (hf : NatExpr i f) :
    NatExpr i (fun x => n * f x) := by
  induction n with
  | zero => simpa using (nconst (i := i) 0)
  | succ n ih => simpa [Nat.succ_mul] using nadd ih hf

private theorem nsum {κ : Type} [Fintype κ] (f : κ → (ι → ℕ) → ℕ)
    (hf : ∀ j, NatExpr i (f j)) : NatExpr i (fun x => ∑ j, f j x) := by
  simpa [NatExpr] using PieceRep.sum (i := i) Finset.univ (fun j x => (f j x : ℚ)) (fun j _ => hf j)

private theorem nle {f g : (ι → ℕ) → ℕ} (hf : NatExpr i f) (hg : NatExpr i g) :
    Regular i (fun x => f x ≤ g x) := by simpa using regular_le hf hg

private theorem nlt {f g : (ι → ℕ) → ℕ} (hf : NatExpr i f) (hg : NatExpr i g) :
    Regular i (fun x => f x < g x) := by simpa using (nle hg hf).not

private theorem neq' {f g : (ι → ℕ) → ℕ} (hf : NatExpr i f) (hg : NatExpr i g) :
    Regular i (fun x => f x = g x) := by simpa [le_antisymm_iff] using (nle hf hg).and (nle hg hf)

private theorem npow (k : ℕ) : NatExpr i (fun x => x i ^ k) := by
  simpa [NatExpr] using ((Represented.const (i := i) 1).polyMul (X^k)).piece

/-- Little-endian base expansion of a fixed tuple. -/
def value {d : ℕ} (t : ℕ) (v : Fin d → ℕ) := ∑ j, t^j.val * v j

private theorem value_succ {d : ℕ} (t : ℕ) (v : Fin (d+1) → ℕ) :
    value t v = v 0 + t * value t (fun j => v j.succ) := by
  simp [value,Fin.sum_univ_succ, pow_succ, Finset.mul_sum, mul_left_comm,mul_comm]

private theorem value_expr {d : ℕ} (j : Fin d → ι) :
    NatExpr i (fun x => value (x i) (fun a => x (j a))) := by
  apply nsum
  intro a
  simpa [NatExpr] using ((Represented.coord (i := i) (j a)).polyMul (X^a.val)).piece

def encode (t : ℕ) : (d : ℕ) → ℕ → Fin d → ℕ
  | 0, _ => Fin.elim0
  | d+1, n => Fin.cons (n % t) (encode t d (n / t))

theorem encode_lt {t : ℕ} (ht : 0 < t) (d n : ℕ) (j : Fin d) : encode t d n j < t := by
  induction d generalizing n with
  | zero => exact Fin.elim0 j
  | succ d ih => cases j using Fin.cases with
    | zero => exact Nat.mod_lt _ ht
    | succ j => exact ih (n/t) j

theorem value_encode {t : ℕ} (ht : 0 < t) (d n : ℕ) (hn : n < t^d) :
    value t (encode t d n) = n := by
  induction d generalizing n with
  | zero => simp_all [value]
  | succ d ih =>
    rw [value_succ]
    simp only [encode, Fin.cons_zero, Fin.cons_succ]
    rw [ih (n/t) ((Nat.div_lt_iff_lt_mul ht).2 (by simpa [pow_succ] using hn))]
    exact Nat.mod_add_div n t

theorem encode_value {t : ℕ} (ht : 0 < t) {d : ℕ} (v : Fin d → ℕ) (hv : ∀ j, v j < t) :
    encode t d (value t v) = v := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    rw [value_succ]
    ext j; cases j using Fin.cases with
    | zero => simp [encode, Nat.mod_eq_of_lt (hv 0)]
    | succ j =>
      simp only [encode, Fin.cons_succ, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt (hv 0),zero_add]
      exact congrFun (ih (fun a => v a.succ) (fun a => hv a.succ)) j

end OBryantNathansonBh.DigitArithmetic
namespace OBryantNathansonBh.DigitArithmetic
open Set Polynomial

variable {ι : Type} [Finite ι]

private theorem regular_collision {k d : ℕ} (i : ι) (digit : Fin d → ι)
    (ih : ∀ a ≤ k, EventuallyQP (fun h => (greedyTerm h a : ℚ))) (q : ℕ) :
    Regular i (fun x => Collision (x i) (greedyPrefix (x i) k)
      (value (x i) (fun j => x (digit j))) q) := by
  let κ := Fin k ⊕ Fin k
  let I : ι ⊕ κ := .inl i
  let left (j : Fin k) : ι ⊕ κ := .inr (.inl j)
  let right (j : Fin k) : ι ⊕ κ := .inr (.inr j)
  let points (z : ι ⊕ κ → ℕ) (j : Fin k) := greedyTerm (z I) (k-j.val)
  let total (u : Fin k → ι ⊕ κ) (z : ι ⊕ κ → ℕ) := ∑ j, z (u j)
  let wt (u : Fin k → ι ⊕ κ) (z : ι ⊕ κ → ℕ) := ∑ j, z (u j) * points z j
  let val (z : ι ⊕ κ → ℕ) := value (z I) (fun j => z (.inl (digit j)))
  have ht (u) : NatExpr I (total u) := nsum _ (fun j => ncoord (u j))
  have hw (u) : NatExpr I (wt u) := by
    apply nsum; intro j
    simpa [points,NatExpr,mul_comm] using
      piece_qp_mul (i := I) (ih (k-j.val) (Nat.sub_le ..)) (Represented.coord (u j))
  have hv : NatExpr I val := value_expr (fun a => Sum.inl (digit a))
  have hrel := (nle (ht left) (ncoord I)).and
    ((nle (nadd (nconst q) (ht right)) (ncoord I)).and
      (neq' (hw left) (nadd (nscale q hv) (hw right))))
  let P (x : ι → ℕ) (z : κ → ℕ) :=
    (∑ j, z (.inl j)) ≤ x i ∧ q + (∑ j, z (.inr j)) ≤ x i ∧
    (∑ j : Fin k, z (.inl j) * greedyTerm (x i) (k-j.val)) =
      q*value (x i) (fun j => x (digit j)) +
        ∑ j : Fin k, z (.inr j) * greedyTerm (x i) (k-j.val)
  have he := Regular.exVec (i := i) (p := P) hrel
  have hq : Regular i (fun _ => 0 < q) := nlt (nconst 0) (nconst q)
  convert hq.and he using 1
  ext x
  simp only [collision_greedyPrefix_iff,and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨a,b,ha,hb,hw⟩
    refine ⟨Sum.elim a b,?_,ha,hb,hw⟩
    rintro (j|j)
    · exact (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ha
    · exact (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (by omega)
  · rintro ⟨z,_,ha,hb,hw⟩
    exact ⟨z ∘ Sum.inl,z ∘ Sum.inr,ha,hb,hw⟩

/-- The finite collision test for the next term. -/
private def Good (h k x : ℕ) : Prop :=
  greedyTerm h k < x ∧ h^k ≤ (k+1).factorial*x ∧
    ¬ ∃ q : Fin (2*(k+1).factorial+1), Collision h (greedyPrefix h k) x q.val

private theorem good_iff {h k x : ℕ} (hh : 2 ≤ h) (hk : 0 < k) :
    Good h k x ↔ greedyTerm h k < x ∧ IsBh h (x :: greedyPrefix h k) := by
  constructor
  · rintro ⟨hx,cut,hn⟩
    refine ⟨hx,?_⟩
    by_contra bad
    obtain ⟨q,hq⟩ := (not_isBh_cons_iff (greedyPrefix_isBh h k)).mp bad
    cases k with
    | zero => omega
    | succ k =>
      have cap := collision_copy_cap hh cut hq
      exact hn ⟨⟨q,Nat.lt_succ_of_le cap⟩,hq⟩
  · rintro ⟨hx,hb⟩
    refine ⟨hx,candidate_lower (by omega) hx.le hb,?_⟩
    rintro ⟨q,hq⟩
    exact (not_isBh_cons_iff (greedyPrefix_isBh h k)).mpr ⟨q,hq⟩ hb

private theorem regular_good {k d : ℕ} (i : ι) (digit : Fin d → ι)
    (ih : ∀ a ≤ k, EventuallyQP (fun h => (greedyTerm h a : ℚ))) :
    Regular i (fun x => Good (x i) k (value (x i) (fun j => x (digit j)))) := by
  have hprev : NatExpr i (fun x => greedyTerm (x i) k) := by
    simpa [NatExpr] using piece_qp_mul (i := i) (ih k le_rfl) (Represented.const 1)
  exact (nlt hprev (value_expr digit)).and ((nle (npow k) (nscale _ (value_expr digit))).and
    ((Regular.exFinite (fun q : Fin (2*(k+1).factorial+1) => regular_collision i digit ih q.val)).not))

private theorem regular_all {κ : Type} [Finite κ] {i : ι} {p : κ → (ι → ℕ) → Prop}
    (hp : ∀ j, Regular i (p j)) : Regular i (fun x => ∀ j, p j x) := by
  classical
  simpa only [not_exists,not_not] using (Regular.exFinite (fun j => (hp j).not)).not

private def ValidDigits {d : ℕ} (h : ℕ) (v : Fin d → ℕ) := ∀ j, v j < h

private def LeastDigits {d : ℕ} (k h : ℕ) (v : Fin d → ℕ) :=
  2 ≤ h ∧ ValidDigits h v ∧ Good h k (value h v) ∧
  ¬ ∃ w : Fin d → ℕ, ValidDigits h w ∧ value h w < value h v ∧ Good h k (value h w)

private theorem regular_least {k d : ℕ} (i : ι) (digit : Fin d → ι)
    (ih : ∀ a ≤ k, EventuallyQP (fun h => (greedyTerm h a : ℚ))) :
    Regular i (fun x => LeastDigits k (x i) (fun j => x (digit j))) := by
  let I : ι ⊕ Fin d := .inl i
  have smaller := (regular_all (fun j : Fin d => nlt (ncoord (Sum.inr j)) (ncoord I))).and
    ((nlt (value_expr (i := I) Sum.inr) (value_expr (fun j => Sum.inl (digit j)))).and
      (regular_good I Sum.inr ih))
  let P (x : ι → ℕ) (w : Fin d → ℕ) :=
    ValidDigits (x i) w ∧ value (x i) w < value (x i) (fun j => x (digit j)) ∧
      Good (x i) k (value (x i) w)
  have he := Regular.exVec (i := i) (p := P) smaller
  have he' : Regular i (fun x => ∃ w, P x w) := by
    convert he using 1
    ext x
    exact exists_congr fun w => ⟨fun hw => ⟨fun j => (hw.1 j).le,hw⟩,And.right⟩
  exact (nle (nconst 2) (ncoord i)).and
    ((regular_all (fun j => nlt (ncoord (digit j)) (ncoord i))).and
      ((regular_good i digit ih).and he'.not))

private theorem least_digits_eq {k h : ℕ} (hk : 0 < k) (hh : 2 ≤ h) (v : Fin (k+1) → ℕ) :
    LeastDigits k h v ↔ v = encode h (k+1) (greedyTerm h (k+1)) := by
  let g := greedyTerm h (k+1)
  have hg := greedyTerm_spec h k
  have hpos : 0 < h := by omega
  have small : g < h^(k+1) := by
    have hu := greedyTerm_pow_bound hh k
    have hr := Nat.mul_le_mul_right (h^k) hh
    change greedyTerm h (k+1) < _
    rw [pow_succ, Nat.mul_comm (h^k)]
    omega
  let w := encode h (k+1) g
  have ew : value h w = g := value_encode hpos _ _ small
  have gw : Good h k g := (good_iff hh hk).mpr ⟨hg.1,hg.2.1⟩
  constructor
  · rintro ⟨_,hv,hgood,hl⟩
    obtain ⟨gt,hb⟩ := (good_iff hh hk).mp hgood
    have le := hg.2.2 _ gt hb
    have eq : value h v = g := by
      by_contra he
      exact hl ⟨w,encode_lt hpos _ _,by rw [ew]; omega, ew.symm ▸ gw⟩
    exact (encode_value hpos v hv).symm.trans (congrArg (encode h (k+1)) eq)
  · rintro rfl
    refine ⟨hh,encode_lt hpos _ _,ew.symm ▸ gw,?_⟩
    rintro ⟨u,_,hlt,hu⟩
    obtain ⟨ht,hb⟩ := (good_iff hh hk).mp hu
    have b := hg.2.2 _ ht hb
    rw [show value h (encode h (k+1) (greedyTerm h (k+1))) = g from ew] at hlt
    omega

end OBryantNathansonBh.DigitArithmetic
namespace OBryantNathansonBh
open Polynomial Set

private theorem EventuallyQP.sum_two {f g : ℕ → ℚ} (hf : EventuallyQP f) (hg : EventuallyQP g) :
    EventuallyQP (fun h => f h + g h) := by
  obtain ⟨m,hm,H,p,hp⟩ := hf
  obtain ⟨n,hn,K,q,hq⟩ := hg
  refine ⟨m*n,Nat.mul_pos hm hn,max H K,fun r => p (r%m) + q (r%n),?_⟩
  intro h hh
  dsimp only
  rw [hp _ (le_trans (le_max_left ..) hh), hq _ (le_trans (le_max_right ..) hh)]
  simp [Nat.mod_mod_of_dvd _ (dvd_mul_right m n),Nat.mod_mod_of_dvd _ (dvd_mul_left n m)]

private theorem EventuallyQP.polynomial (p : ℚ[X]) : EventuallyQP (fun h => p.eval (h : ℚ)) :=
  ⟨1,by decide,0,fun _ => p,fun _ _ => rfl⟩

private theorem EventuallyQP.mul_power {f : ℕ → ℚ} (hf : EventuallyQP f) (a : ℕ) :
    EventuallyQP (fun h => (h : ℚ)^a * f h) := by
  obtain ⟨m,hm,H,p,hp⟩ := hf
  exact ⟨m,hm,H,fun r => X^a * p r,fun h hh => by simp [hp h hh]⟩

private theorem EventuallyQP.sum {κ : Type} (s : Finset κ) (f : κ → ℕ → ℚ)
    (hf : ∀ j ∈ s, EventuallyQP (f j)) : EventuallyQP (fun h => ∑ j ∈ s, f j h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EventuallyQP.polynomial 0
  | insert j s hj ih =>
    simpa [hj] using (hf j (by simp)).sum_two (ih (fun a ha => hf a (by simp [ha])))

private theorem EventuallyQP.eventual_congr {f g : ℕ → ℚ} (hf : EventuallyQP f) {K : ℕ}
    (he : ∀ h ≥ K, f h = g h) : EventuallyQP g := by
  obtain ⟨m,hm,H,p,hp⟩ := hf
  exact ⟨m,hm,max H K,p,fun h hh =>
    (he _ (le_trans (le_max_right ..) hh)).symm.trans (hp _ (le_trans (le_max_left ..) hh))⟩

namespace DigitArithmetic

private noncomputable def termDigit (k : ℕ) (j : Fin (k+1)) (h : ℕ) : ℕ :=
  if 2 ≤ h then encode h (k+1) (greedyTerm h (k+1)) j else 0

private theorem digit_graph {k : ℕ} (hk : 0 < k)
    (ih : ∀ a ≤ k, EventuallyQP (fun h => (greedyTerm h a : ℚ))) (j : Fin (k+1)) :
    IsSemilinearSet {z : ℕ × ℕ | z.2 = termDigit k j z.1} := by
  let ι := Unit ⊕ Fin (k+1)
  let i : ι := Sum.inl ()
  let read (l : ι) := Pi.evalAddMonoidHom (fun _ : ι => ℕ) l
  let proj := (read i).prod (read (.inr j))
  have hs := regular_least i Sum.inr ih
  unfold Regular at hs
  let early : Finset (ℕ × ℕ) := {(0,0),(1,0)}
  convert (IsSemilinearSet.of_finite early.finite_toSet).union (hs.image proj) using 1
  ext z
  rcases z with ⟨h,y⟩
  change (y = termDigit k j h) ↔ ((h,y) ∈ early ∨ ∃ z, _ ∧ proj z = (h,y))
  constructor
  · rintro rfl
    by_cases hh : 2 ≤ h
    · right
      let v := encode h (k+1) (greedyTerm h (k+1))
      refine ⟨Sum.elim (fun _ => h) v, ⟨⟨by change 1 ≤ h; omega, ?_⟩, ?_⟩, ?_⟩
      · rintro (u|l)
        · exact le_rfl
        · exact (encode_lt (by omega : 0 < h) _ _ l).le
      · exact (least_digits_eq hk hh v).mpr rfl
      · exact Prod.ext rfl (by change v j = termDigit k j h; simp [termDigit,hh,v])
    · left
      obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
      all_goals simp [early,termDigit]
  · rintro (he|⟨z,⟨_,hz⟩,he⟩)
    · simp [early] at he
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [termDigit]
    · have ha : z i = h := congrArg Prod.fst he
      have hb : z (.inr j) = y := congrArg Prod.snd he
      change LeastDigits k (z i) (fun l => z (.inr l)) at hz
      rw [ha] at hz
      have hh := hz.1
      have hv := (least_digits_eq hk hh _).mp hz
      simpa [termDigit,hh,← hb] using congrFun hv j

private theorem qp_step {k : ℕ} (hk : 0 < k)
    (ih : ∀ a ≤ k, EventuallyQP (fun h => (greedyTerm h a : ℚ))) :
    EventuallyQP (fun h => (greedyTerm h (k+1) : ℚ)) := by
  have dig (j : Fin (k+1)) : EventuallyQP (fun h => (termDigit k j h : ℚ)) :=
    SemilinearSelection.polynomial_on_residues _ (digit_graph hk ih j)
  apply (EventuallyQP.sum Finset.univ _ (fun j _ => (dig j).mul_power j.val)).eventual_congr (K := 2)
  intro h hh
  have limit : greedyTerm h (k+1) < h^(k+1) := by
    have := greedyTerm_pow_bound hh k
    have := Nat.mul_le_mul_right (h^k) hh
    rw [pow_succ,Nat.mul_comm (h^k)]
    omega
  have hv := value_encode (by omega : 0 < h) (k+1) _ limit
  simpa [termDigit, hh, value] using (show (value h (encode h (k+1) (greedyTerm h (k+1))) : ℚ) = _ by exact_mod_cast hv)

end DigitArithmetic

/-- Every fixed positive greedy index is eventually a rational quasipolynomial in the order. -/
theorem greedyTerm_eventually_quasipolynomial (k : ℕ) :
    EventuallyQP (fun h => (greedyTerm h k : ℚ)) := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨1,by decide,0,fun _ => 0,by simp⟩
    | succ k =>
      by_cases hk : 0 < k
      · exact DigitArithmetic.qp_step hk (fun a ha => ih a (by omega))
      · obtain rfl : k = 0 := by omega
        exact ⟨1,by decide,0,fun _ => 1,by simp⟩

#print axioms greedyTerm_eventually_quasipolynomial

end OBryantNathansonBh
namespace OBryantNathansonBh

open Filter Polynomial

/-- If p eventually has smaller degree, the ratio p/q tends to zero, even along natural inputs. -/
private theorem degree_le_of_frequent_comparison (p q : ℚ[X])
    (hb : ∃ᶠ h : ℕ in atTop, 0 < q.eval (h : ℚ) ∧ q.eval (h : ℚ) ≤ p.eval (h : ℚ)) :
    q.degree ≤ p.degree := by
  by_contra! hlt
  have small : ∀ᶠ h : ℕ in atTop, p.eval (h : ℚ) / q.eval (h : ℚ) < 1 := by
    exact ((Polynomial.div_tendsto_atTop_zero_of_degree_lt hlt).comp
      tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds (by norm_num : (0 : ℚ) < 1))
  obtain ⟨h, ⟨hq, hle⟩, hlt'⟩ := (hb.and_eventually small).exists
  exact (not_lt_of_ge hle) (by simpa using (div_lt_iff₀ hq).mp hlt')

/-- Every polynomial agreeing with the greedy term on an unbounded set has the forced degree. -/
theorem degree_of_frequent_greedyTerm (p : ℚ[X]) (k : ℕ)
    (hag : ∃ᶠ h : ℕ in atTop, p.eval (h : ℚ) = (greedyTerm h (k+1) : ℚ)) :
    p.natDegree = k := by
  have freq := hag.and_eventually (eventually_ge_atTop 2)
  have hi : p.degree ≤ (C (2 : ℚ) * X^k).degree := by
    apply degree_le_of_frequent_comparison
    apply freq.mono
    rintro h ⟨hp, hh⟩
    rw [hp]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    constructor
    · exact_mod_cast Nat.zero_lt_of_lt (greedyTerm_lt_succ h k)
    · exact_mod_cast (Nat.le_trans (Nat.le_add_right _ 1) (greedyTerm_pow_bound hh k))
  have lo : (X^k : ℚ[X]).degree ≤ (C ((k+1).factorial : ℚ) * p).degree := by
    apply degree_le_of_frequent_comparison
    apply freq.mono
    rintro h ⟨hp, hh⟩
    simp only [eval_mul, eval_C, eval_pow, eval_X, hp]
    constructor
    · exact_mod_cast (pow_pos (by omega : 0 < h) k)
    · exact_mod_cast (greedyTerm_lower (k := k) (by omega : 0 < h))
  rw [degree_C_mul (by norm_num), degree_X_pow] at hi
  rw [degree_C_mul (by exact_mod_cast (k+1).factorial_ne_zero), degree_X_pow] at lo
  exact natDegree_eq_of_degree_eq_some (le_antisymm hi lo)

/-- The same degree holds when the polynomial is expressed in the progression index. -/
theorem degree_on_progression (p : ℚ[X]) (k d r : ℕ) (hd : 0 < d)
    (hag : ∀ᶠ t : ℕ in atTop, p.eval (t : ℚ) = (greedyTerm (d*t+r) (k+1) : ℚ)) :
    p.natDegree = k := by
  let a : ℚ[X] := C ((d : ℚ)⁻¹) * (X-C (r : ℚ))
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdeg : a.natDegree = 1 := by
    dsimp [a]
    rw [natDegree_C_mul (inv_ne_zero hd'), natDegree_X_sub_C]
  have hf : ∃ᶠ h : ℕ in atTop, (p.comp a).eval (h : ℚ) = (greedyTerm h (k+1) : ℚ) := by
    rw [frequently_atTop]
    intro b
    obtain ⟨t, htb, ht⟩ := ((eventually_ge_atTop b).and hag).exists
    refine ⟨d*t+r, (htb.trans (Nat.le_mul_of_pos_left t hd)).trans (Nat.le_add_right _ _), ?_⟩
    rw [eval_comp]
    have hv : a.eval ((d*t+r : ℕ) : ℚ) = t := by
      simp [a, hd']
    rw [hv, ht]
  simpa [natDegree_comp, hdeg] using degree_of_frequent_greedyTerm (p.comp a) k hf

theorem degrees_of_residue_formula (M H k : ℕ) (_hM : 0 < M) (p : ℕ → ℚ[X])
    (hp : ∀ h ≥ H, (greedyTerm h (k+1) : ℚ) = (p (h%M)).eval (h : ℚ)) (r : Fin M) :
    (p r.val).natDegree = k := by
  apply degree_of_frequent_greedyTerm
  exact ((Nat.frequently_mod_eq r.isLt).and_eventually (eventually_ge_atTop H)).mono
    fun h ⟨hm, hH⟩ => by simpa [hm] using (hp h hH).symm

#print axioms degrees_of_residue_formula
#print axioms degree_on_progression
#print axioms degree_of_frequent_greedyTerm

end OBryantNathansonBh
namespace OBryantNathansonBh
open Polynomial

/-- Each residue polynomial for the k-th positive term has degree exactly k-1.
The successor indexing includes the constant first positive term. -/
theorem greedyTerm_quasipolynomial_degree (k : ℕ) :
    ∃ M > 0, ∃ H : ℕ, ∃ p : ℕ → ℚ[X],
      (∀ h ≥ H, (greedyTerm h (k+1) : ℚ) = (p (h%M)).eval (h : ℚ)) ∧
      ∀ r : Fin M, (p r.val).natDegree = k := by
  obtain ⟨M,hM,H,p,hp⟩ := greedyTerm_eventually_quasipolynomial (k+1)
  exact ⟨M,hM,H,p,hp,degrees_of_residue_formula M H k hM p hp⟩

#print axioms greedyTerm_quasipolynomial_degree

end OBryantNathansonBh
