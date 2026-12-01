import Init.Data.List.Lemmas
import Init.Data.List.Nat.Sum
import Lean.Elab.Tactic.Omega

/-!
# A negative clone Schur coefficient in a minor of Petrov and Scott's matrix

Words in two letters encode both Fibonacci indices and free monomials. For
monomial coefficient functions only, the word is stored in reverse order so
right multiplication acts on its first letter. All public matrix formulas and
Schur indices are written in their usual order.
-/

namespace PetrovScottS3

inductive Letter where | x | y
  deriving DecidableEq, Repr

open Letter
abbrev Word := List Letter

def weight : Word → Nat
  | [] => 0
  | x :: w => weight w + 1
  | y :: w => weight w + 2

abbrev Poly := Word → Int
abbrev BiPoly := Word → Word → Int

/-- Coefficients after right multiplication by one generator. -/
def right (a : Letter) (p : Poly) : Poly
  | [] => 0
  | b :: w => if a = b then p w else 0

def unitPoly : Poly := fun w => if w = [] then 1 else 0

/-- The first component is Okada's s_w. The second is the sum of s_v over
the immediate predecessors of w. For 2w, its predecessors are 1w and all 2v
with v a predecessor of w, so their Schur sum is s_w X. -/
def schurAndLower : Word → Poly × Poly
  | [] => (unitPoly, fun _ => 0)
  | x :: w =>
    let (s, d) := schurAndLower w
    (fun m => right x s m - right y d m, s)
  | y :: w =>
    let (s, _) := schurAndLower w
    (right y s, right x s)

def schur (w : Word) : Poly := (schurAndLower w).1

def lower (w : Word) : Poly := (schurAndLower w).2

/-- Lower covers in the Young-Fibonacci lattice. -/
def predecessors : Word → List Word
  | [] => []
  | x :: w => [w]
  | y :: w => (x :: w) :: (predecessors w).map (y :: ·)

private theorem zero_sum (xs : List Word) : (xs.map (fun _ => (0 : Int))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem lower_eq_predecessor_sum (w m : Word) :
    lower w m = ((predecessors w).map (fun z => schur z m)).sum := by
  induction w generalizing m with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | x => simp [lower, predecessors, schur, schurAndLower]
    | y =>
      cases m with
      | nil =>
        simp [lower, predecessors, schur, schurAndLower, right, List.map_map,
          Function.comp_def, zero_sum]
      | cons b m =>
        cases b with
        | x =>
          simp [lower, predecessors, schur, schurAndLower, right, List.map_map,
            Function.comp_def, zero_sum]
        | y =>
          have hi := ih m
          simp [lower, predecessors, schur, schurAndLower, right, List.map_map,
            Function.comp_def] at hi ⊢
          rw [hi]
          exact (Int.add_left_neg _).symm

theorem schur_recursion (w m : Word) :
    schur (x :: w) m = right x (schur w) m -
      right y (fun u => ((predecessors w).map (fun z => schur z u)).sum) m ∧
    schur (y :: w) m = right y (schur w) m := by
  have h : lower w = fun u => ((predecessors w).map (fun z => schur z u)).sum :=
    funext (lower_eq_predecessor_sum w)
  change right x (schur w) m - right y (lower w) m = _ ∧ _ = _
  rw [h]
  exact ⟨rfl, rfl⟩

private def supported (p : Poly) (d : Int) := ∀ m, (weight m : Int) ≠ d → p m = 0

private theorem right_supported {p : Poly} {d : Int} (h : supported p d) (a : Letter) :
    supported (right a p) (d + (weight [a] : Int)) := by
  intro m hm
  cases m with
  | nil => rfl
  | cons b m =>
    cases a <;> cases b <;> simp [right, weight] at hm ⊢ <;>
      exact h m (by omega)

private theorem homogeneous (w : Word) :
    supported (schur w) (weight w) ∧ supported (lower w) ((weight w : Int) - 1) := by
  induction w with
  | nil =>
    constructor
    · intro m hm
      cases m with
      | nil => exact False.elim (hm rfl)
      | cons a m => rfl
    · intro _ _
      rfl
  | cons a w ih =>
    obtain ⟨hs, hd⟩ := ih
    cases a with
    | x =>
      constructor
      · intro m hm
        change right x (schur w) m - right y (lower w) m = 0
        have h1 := right_supported hs x m
        have h2 := right_supported hd y m
        simp [weight] at hm h1 h2
        rw [h1 (by omega), h2 (by omega)]
        decide
      · intro m hm
        exact hs m (by simp [weight] at hm <;> omega)
    | y =>
      constructor
      · intro m hm
        exact right_supported hs y m (by simp [weight] at hm ⊢ <;> omega)
      · intro m hm
        exact right_supported hs x m (by simp [weight] at hm ⊢ <;> omega)

/-- All words of degree n, in prefix order. -/
def wordsOfWeight : Nat → List Word
  | 0 => [[]]
  | 1 => [[x]]
  | n + 2 => (wordsOfWeight (n + 1)).map (x :: ·) ++ (wordsOfWeight n).map (y :: ·)

private theorem in_wordsOfWeight (w : Word) : w ∈ wordsOfWeight (weight w) := by
  induction w with
  | nil => decide
  | cons a w ih =>
    cases a with
    | x =>
      cases h : weight w with
      | zero =>
        have hw : w = [] := by cases w <;> simp_all [weight] <;> rename_i b _ <;> cases b <;> simp [weight] at h
        subst w
        decide
      | succ n =>
        rw [h] at ih
        simp [weight, h, wordsOfWeight, ih]
    | y => simp [weight, wordsOfWeight, ih]

/-- On forward monomials this functional has values 2 on XXXX, 1 on YXX
and XYX, and zero on every other word. -/
def dual121 (p : Poly) : Int := 2 * p [x,x,x,x] + p [x,x,y] + p [x,y,x]

def w121 : Word := [x,y,x]

theorem dual121_on_schur (w : Word) :
    dual121 (schur w) = if w = w121 then 1 else 0 := by
  by_cases h : weight w = 4
  · have hw := in_wordsOfWeight w
    rw [h] at hw
    have cert : ∀ v ∈ wordsOfWeight 4,
        dual121 (schur v) = if v = w121 then 1 else 0 := by decide
    exact cert w hw
  · have hw : w ≠ w121 := fun e => h (e ▸ rfl)
    have off (v : Word) (hv : weight v = 4) := (homogeneous w).1 v (by omega)
    simp [dual121, hw, off _ (show weight [x,x,x,x] = 4 from rfl),
      off _ (show weight [x,x,y] = 4 from rfl), off _ (show weight [x,y,x] = 4 from rfl)]

/-- Signed term with forward words. We use terms for both monomial and
Schur expansions, distinguished by their interpretation. -/
structure Term where
  left : Word
  right : Word
  coeff : Int
  deriving DecidableEq, Repr

abbrev Terms := List Term

def atom (a b : Word) : Terms := [⟨a,b,1⟩]

def neg (p : Terms) : Terms := p.map fun t => { t with coeff := -t.coeff }

def sub (p q : Terms) : Terms := p ++ neg q

/-- The two free alphabets commute with each other. Within each alphabet,
multiplication concatenates in its own left-to-right order. -/
def mul (p q : Terms) : Terms := p.flatMap fun t => q.map fun u =>
  ⟨t.left ++ u.left, t.right ++ u.right, t.coeff * u.coeff⟩

def symbol (w : Word) : Poly := fun m => if m = w.reverse then 1 else 0

def expand (basis : Word → Poly) : Terms → BiPoly
  | [] => fun _ _ => 0
  | t :: ts => fun i j =>
      t.coeff * (basis t.left i * basis t.right j) + expand basis ts i j

def coefficient121 (p : BiPoly) : Int :=
  dual121 fun i => dual121 (p i)

/-- The coefficient at (121,121) recorded in an arbitrary list of Schur terms. -/
def recorded121 : Terms → Int
  | [] => 0
  | t :: ts => (if t.left = w121 ∧ t.right = w121 then t.coeff else 0) + recorded121 ts

private theorem coefficient_cons (t : Term) (ts : Terms) :
    coefficient121 (expand schur (t :: ts)) =
      t.coeff * (dual121 (schur t.left) * dual121 (schur t.right)) +
        coefficient121 (expand schur ts) := by
  unfold coefficient121 dual121
  simp only [expand]
  simp only [Int.mul_add, Int.add_mul]
  ac_rfl

/-- The dual functional extracts the stated coefficient in every finite
Schur expansion, including expansions containing words of other degrees. -/
theorem coefficient_of_schur_expansion (ts : Terms) :
    coefficient121 (expand schur ts) = recorded121 ts := by
  induction ts with
  | nil => decide
  | cons t ts ih =>
    rw [coefficient_cons, dual121_on_schur, dual121_on_schur, ih]
    by_cases h : t.left = w121 <;> by_cases k : t.right = w121 <;> simp [recorded121, h, k]

def p := atom [x] []
def q := atom [y] []
def X := atom [] [x]
def Y := atom [] [y]
def A := mul p X
def B := mul q (sub (mul X X) Y) ++ mul (sub (mul p p) q) Y
def C := mul (mul q p) (mul Y X)

/-- Entries of the banded matrix S_n. Indices here start at zero. -/
def matrixEntry {n : Nat} (i j : Fin n) : Terms :=
  if i.val = j.val + 1 then atom [] []
  else if j.val = i.val then A
  else if j.val = i.val + 1 then B
  else if j.val = i.val + 2 then C
  else []

/-- Goodman and Kerov's two-by-two determinant takes factors in column order. -/
def columnMinor {n : Nat} (i k j l : Fin n) : Terms :=
  sub (mul (matrixEntry i j) (matrixEntry k l)) (mul (matrixEntry k j) (matrixEntry i l))

def shiftedMinor := @columnMinor 3 0 1 1 2

theorem shiftedMinor_eq : shiftedMinor = sub (mul B B) (mul A C) := rfl

theorem larger_matrix_same_minor (n : Nat) (hn : 3 ≤ n) :
    @columnMinor n ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = shiftedMinor := rfl

theorem shiftedMinor_coefficient :
    coefficient121 (expand symbol shiftedMinor) = -1 := by decide

/-- Nonzero terms of the complete Schur expansion, in lexicographic index order. -/
def schurCertificate : Terms :=
  let a := [x,x,x,x]
  let b := [x,x,y]
  let c := [x,y,x]
  let d := [y,x,x]
  let e := [y,y]
  [⟨a,e,1⟩, ⟨b,d,1⟩, ⟨c,c,-1⟩, ⟨d,b,1⟩, ⟨d,d,1⟩,
   ⟨d,e,1⟩, ⟨e,a,1⟩, ⟨e,d,1⟩, ⟨e,e,1⟩]

private theorem expand_vanishes {basis : Word → Poly} {i j : Word} (ts : Terms)
    (h : ∀ t ∈ ts, basis t.left i = 0 ∨ basis t.right j = 0) :
    expand basis ts i j = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have tail := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rcases h t (by simp) with hzero | hzero <;> simp [expand, tail, hzero]

/-- The certificate is a polynomial identity at every pair of free monomials. -/
theorem shiftedMinor_full_expansion : expand schur schurCertificate = expand symbol shiftedMinor := by
  funext i j
  by_cases h : weight i = 4 ∧ weight j = 4
  · have checked : ∀ a ∈ wordsOfWeight 4, ∀ b ∈ wordsOfWeight 4,
        expand schur schurCertificate a b = expand symbol shiftedMinor a b := by decide
    exact checked i (h.1 ▸ in_wordsOfWeight i) j (h.2 ▸ in_wordsOfWeight j)
  · have hs : ∀ t ∈ schurCertificate, weight t.left = 4 ∧ weight t.right = 4 := by decide
    have hm : ∀ t ∈ shiftedMinor, weight t.left.reverse = 4 ∧ weight t.right.reverse = 4 := by decide
    have lhs : expand schur schurCertificate i j = 0 := by
      apply expand_vanishes
      intro t ht
      obtain ⟨hl, hr⟩ := hs t ht
      by_cases hi : weight i = 4
      · exact Or.inr ((homogeneous t.right).1 j (by omega))
      · exact Or.inl ((homogeneous t.left).1 i (by omega))
    have rhs : expand symbol shiftedMinor i j = 0 := by
      apply expand_vanishes
      intro t ht
      obtain ⟨hl, hr⟩ := hm t ht
      by_cases hi : i = t.left.reverse
      · have hj : j ≠ t.right.reverse := fun e => h ⟨hi ▸ hl, e ▸ hr⟩
        exact Or.inr (by simp [symbol, hj])
      · exact Or.inl (by simp [symbol, hi])
    exact lhs.trans rhs.symm

theorem any_expansion_has_negative_coefficient {ts : Terms}
    (h : expand schur ts = expand symbol shiftedMinor) : recorded121 ts = -1 := by
  rw [← coefficient_of_schur_expansion, h, shiftedMinor_coefficient]

theorem no_positive_expansion :
    ¬ ∃ ts : Terms, (∀ t ∈ ts, 0 ≤ t.coeff) ∧ expand schur ts = expand symbol shiftedMinor := by
  intro hex
  obtain ⟨ts, pos, eq⟩ := hex
  have nonneg (us : Terms) (hu : ∀ t ∈ us, 0 ≤ t.coeff) : 0 ≤ recorded121 us := by
    induction us with
    | nil => decide
    | cons t us ih =>
      have ht := hu t (by simp)
      have hu' := ih (fun u h => hu u (List.mem_cons_of_mem _ h))
      simp only [recorded121]
      split <;> omega
  have := nonneg ts pos
  rw [any_expansion_has_negative_coefficient eq] at this
  omega

/-- Reversing monomials in each alphabet conjugates right and left word conventions. -/
def reverseBoth (f : BiPoly) : BiPoly := fun u v => f u.reverse v.reverse

def oppositeSchur (w : Word) : Poly := fun m => schur w m.reverse

theorem opposite_coefficient_of_schur_expansion (ts : Terms) :
    coefficient121 (reverseBoth (expand oppositeSchur ts)) = recorded121 ts := by
  have h : ∀ u v, expand oppositeSchur ts u.reverse v.reverse = expand schur ts u v := by
    induction ts with
    | nil => intro u v; rfl
    | cons t ts ih => intro u v; simp [expand, oppositeSchur, ih]
  have heq : reverseBoth (expand oppositeSchur ts) = expand schur ts :=
    funext (fun u => funext (h u))
  rw [heq, coefficient_of_schur_expansion]

theorem opposite_word_minor_coefficient :
    coefficient121 (reverseBoth (expand symbol shiftedMinor)) = -1 := by decide

/-- The commutative specialization p=x=t, q=y=1 evaluated at an integer t. -/
def specializedValue (t : Int) (p : Terms) : Int := (p.map fun u =>
  u.coeff * t ^ (u.left.count x + u.right.count x)).sum

def block (i j : Fin 2) : Terms :=
  matrixEntry (⟨i.val, by omega⟩ : Fin 3) (⟨j.val + 1, by omega⟩ : Fin 3)

def complement (i : Fin 2) : Fin 2 := ⟨1 - i.val, by omega⟩

/-- In the commutative specialization the numerator of the quasideterminant
is the signed determinant and the denominator is the complementary entry. -/
def pivotNumerator (i j : Fin 2) (t : Int) : Int :=
  (if i = j then 1 else -1) * specializedValue t shiftedMinor

def pivotDenominator (i j : Fin 2) (t : Int) : Int :=
  specializedValue t (block (complement i) (complement j))

theorem pivot_pole_certificate (i j : Fin 2) :
    let t : Int := if i = j then 1 else 0
    pivotDenominator i j t = 0 ∧ pivotNumerator i j t ≠ 0 ∧
      pivotDenominator i j 2 ≠ 0 := by
  revert i j
  decide

/-- No integer-valued specialization of a finite integral Schur expansion can
satisfy the cleared quasideterminant identity. Both sides of a cleared
polynomial identity can be evaluated even where the denominator vanishes. -/
theorem no_cleared_quasideterminant_identity (i j : Fin 2) :
    ¬ ∃ f : Int → Int, ∀ t, f t * pivotDenominator i j t = pivotNumerator i j t := by
  intro h
  obtain ⟨f, hf⟩ := h
  let t : Int := if i = j then 1 else 0
  obtain ⟨hzero, hnum, _⟩ := pivot_pole_certificate i j
  exact hnum (by simpa [t, hzero] using (hf t).symm)

#print axioms opposite_coefficient_of_schur_expansion
#print axioms opposite_word_minor_coefficient
#print axioms pivot_pole_certificate
#print axioms no_cleared_quasideterminant_identity
#print axioms lower_eq_predecessor_sum
#print axioms schur_recursion
#print axioms dual121_on_schur
#print axioms coefficient_of_schur_expansion
#print axioms shiftedMinor_full_expansion
#print axioms shiftedMinor_eq
#print axioms larger_matrix_same_minor
#print axioms shiftedMinor_coefficient
#print axioms any_expansion_has_negative_coefficient
#print axioms no_positive_expansion

end PetrovScottS3
