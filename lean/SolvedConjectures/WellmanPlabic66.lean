import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# A six-strand counterexample to the exclusivity clause of Wellman 6.6

A label is the six-bit mask of a three-element boundary subset. Collections
are ordinary finite sets of labels. The vertex predicate uses inclusion
maximality and the edge predicate constructs the four sides and two diagonals
of a square. The finite distance certificate is checked against these rules.
-/

namespace WellmanPlabic66

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Collection := Finset ℕ
abbrev VertexIndex := Fin 34

/-- Boundary bit zero denotes point 1. -/
def triple (a b c : ℕ) : ℕ := 2^a + 2^b + 2^c

def boundary := List.range 6

/-- All triples of distinct boundary points, taken in increasing order. -/
def labels : List ℕ := (boundary.sublistsLen 3).filterMap fun
  | [a,b,c] => some (triple a b c)
  | _ => none

def quadruples := boundary.sublistsLen 4

/-- Read the four points in cyclic order from their smallest element.
Both possible starting colors are tested. -/
def separated (x y : ℕ) : Bool :=
  let onlyX := fun i => x.testBit i && !y.testBit i
  let onlyY := fun i => y.testBit i && !x.testBit i
  quadruples.all fun
    | [a,b,c,d] =>
      !(onlyX a && onlyY b && onlyX c && onlyY d ||
        onlyY a && onlyX b && onlyY c && onlyX d)
    | _ => true

/-- Conflict masks accelerate repeated tests on the twenty legal triples. -/
private def conflictMasks : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 4504011950522368, 0, 1130572902563840, 0, 0,
  0, 0, 0, 24601572671488, 0, 1150364107671552, 24189255821312, 0,
  0, 5651764644675584, 4521329254473728, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1130298020988928, 36186112, 0,
  0, 5629499541028864, 4503737106702336, 0, 107479040, 0, 0, 0,
  0, 0, 2336497868800, 0, 6597170432000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def fastSeparated (a b : ℕ) : Bool := !(conflictMasks[a]!).testBit b

private theorem fast_correct : ∀ a ∈ labels, ∀ b ∈ labels,
    fastSeparated a b = separated a b := by
  intro a ha
  fin_cases ha <;> decide +kernel

def Weak (C : Collection) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, separated x y = true

/-- Inclusion maximality among all weakly separated collections of triples. -/
def Maximal (C : Collection) : Prop :=
  C ⊆ labels.toFinset ∧ Weak C ∧
    ∀ D : Collection, D ⊆ labels.toFinset → Weak D → C ⊆ D → C = D

def frozen : List ℕ := [7, 14, 28, 56, 49, 35]

def mutableLabels : List ℕ := labels.filter (fun x => x ∉ frozen)

/-- The include-or-skip search prunes an inclusion only when it conflicts
with a label already kept. The leaves cover every weakly separated choice. -/
private def leaves : List ℕ → List ℕ → List (List ℕ)
  | [], kept => [kept]
  | x :: xs, kept =>
    (if kept.all (fastSeparated x) then leaves xs (x :: kept) else []) ++ leaves xs kept

private theorem coveredByLeaf (S : Collection) (hS : Weak S)
    (legal : S ⊆ labels.toFinset) (xs kept : List ℕ) (hk : ∀ x ∈ kept, x ∈ S)
    (cover : ∀ x ∈ S, x ∈ frozen ∨ x ∈ kept ∨ x ∈ xs) :
    ∃ leaf ∈ leaves xs kept, ∀ x ∈ S, x ∈ frozen ∨ x ∈ leaf := by
  induction xs generalizing kept with
  | nil =>
    refine ⟨kept, by simp [leaves], ?_⟩
    simpa using cover
  | cons a xs ih =>
    by_cases ha : a ∈ S
    · have ok : kept.all (fastSeparated a) = true := by
        apply List.all_eq_true.mpr
        intro b hb
        rw [fast_correct a (List.mem_toFinset.mp (legal ha)) b
          (List.mem_toFinset.mp (legal (hk _ hb)))]
        exact hS a ha b (hk _ hb)
      have hk' : ∀ x ∈ a :: kept, x ∈ S := by simpa [ha] using hk
      have cover' : ∀ x ∈ S, x ∈ frozen ∨ x ∈ a :: kept ∨ x ∈ xs := by
        intro x hx
        specialize cover x hx
        simp only [List.mem_cons] at cover ⊢
        tauto
      obtain ⟨l,hl,hs⟩ := ih (a :: kept) hk' cover'
      exact ⟨l, by simp [leaves,ok,hl], hs⟩
    · have cover' : ∀ x ∈ S, x ∈ frozen ∨ x ∈ kept ∨ x ∈ xs := by
        intro x hx
        have ne : x ≠ a := fun he => ha (he ▸ hx)
        simpa [ne] using cover x hx
      obtain ⟨l,hl,hs⟩ := ih kept hk cover'
      exact ⟨l, List.mem_append_right _ hl, hs⟩

/-- All six triples occurring in a square are formed from its boundary
quadruple and a fifth, disjoint point. -/
structure Square where
  sides : Collection
  ac : ℕ
  bd : ℕ

def squares : List Square := quadruples.flatMap fun
  | [a,b,c,d] => (boundary.filter (· ∉ [a,b,c,d])).map fun e =>
    ⟨{triple e a b, triple e b c, triple e c d, triple e d a},
      triple e a c, triple e b d⟩
  | _ => []

def flip (C : Collection) (s : Square) : Option Collection :=
  if s.sides ⊆ C then
    if s.ac ∈ C ∧ s.bd ∉ C then some (insert s.bd (C.erase s.ac))
    else if s.bd ∈ C ∧ s.ac ∉ C then some (insert s.ac (C.erase s.bd))
    else none
  else none

def successors (C : Collection) := squares.filterMap (flip C)

def SquareMove (C D : Collection) : Prop := D ∈ successors C

/-! ## Finite certificates -/

private def vertexTable : Vector (List ℕ) 34 := #v[
  [7, 11, 13, 14, 19, 25, 28, 35, 49, 56],
  [7, 11, 13, 14, 25, 28, 35, 41, 49, 56],
  [7, 11, 13, 14, 28, 35, 41, 44, 49, 56],
  [7, 11, 14, 19, 25, 26, 28, 35, 49, 56],
  [7, 11, 14, 19, 26, 28, 35, 49, 50, 56],
  [7, 11, 14, 25, 26, 28, 35, 41, 49, 56],
  [7, 11, 14, 26, 28, 35, 41, 42, 49, 56],
  [7, 11, 14, 26, 28, 35, 42, 49, 50, 56],
  [7, 11, 14, 28, 35, 41, 42, 44, 49, 56],
  [7, 11, 14, 28, 35, 42, 44, 49, 50, 56],
  [7, 13, 14, 19, 21, 25, 28, 35, 49, 56],
  [7, 13, 14, 19, 21, 28, 35, 49, 52, 56],
  [7, 13, 14, 21, 25, 28, 35, 37, 49, 56],
  [7, 13, 14, 21, 28, 35, 37, 49, 52, 56],
  [7, 13, 14, 25, 28, 35, 37, 41, 49, 56],
  [7, 13, 14, 28, 35, 37, 41, 44, 49, 56],
  [7, 13, 14, 28, 35, 37, 44, 49, 52, 56],
  [7, 14, 19, 21, 22, 25, 28, 35, 49, 56],
  [7, 14, 19, 21, 22, 28, 35, 49, 52, 56],
  [7, 14, 19, 22, 25, 26, 28, 35, 49, 56],
  [7, 14, 19, 22, 26, 28, 35, 49, 50, 56],
  [7, 14, 19, 22, 28, 35, 49, 50, 52, 56],
  [7, 14, 21, 22, 25, 28, 35, 37, 49, 56],
  [7, 14, 21, 22, 28, 35, 37, 49, 52, 56],
  [7, 14, 22, 26, 28, 35, 38, 49, 50, 56],
  [7, 14, 22, 28, 35, 37, 38, 49, 52, 56],
  [7, 14, 22, 28, 35, 38, 49, 50, 52, 56],
  [7, 14, 26, 28, 35, 38, 41, 42, 49, 56],
  [7, 14, 26, 28, 35, 38, 42, 49, 50, 56],
  [7, 14, 28, 35, 37, 38, 41, 44, 49, 56],
  [7, 14, 28, 35, 37, 38, 44, 49, 52, 56],
  [7, 14, 28, 35, 38, 41, 42, 44, 49, 56],
  [7, 14, 28, 35, 38, 42, 44, 49, 50, 56],
  [7, 14, 28, 35, 38, 44, 49, 50, 52, 56]
]

private def neighborTable : Vector (List VertexIndex) 34 := #v[
  [1, 3, 10],
  [0, 2, 5, 14],
  [1, 8, 15],
  [0, 4, 5, 19],
  [3, 7, 20],
  [1, 3, 6],
  [5, 7, 8, 27],
  [4, 6, 9, 28],
  [2, 6, 9, 31],
  [7, 8, 32],
  [0, 11, 12, 17],
  [10, 13, 18],
  [10, 13, 14, 22],
  [11, 12, 16, 23],
  [1, 12, 15],
  [2, 14, 16, 29],
  [13, 15, 30],
  [10, 18, 19, 22],
  [11, 17, 21, 23],
  [3, 17, 20],
  [4, 19, 21, 24],
  [18, 20, 26],
  [12, 17, 23],
  [13, 18, 22, 25],
  [20, 26, 28],
  [23, 26, 30],
  [21, 24, 25, 33],
  [6, 28, 31],
  [7, 24, 27, 32],
  [15, 30, 31],
  [16, 25, 29, 33],
  [8, 27, 29, 32],
  [9, 28, 31, 33],
  [26, 30, 32]
]

private def distanceTable : Vector (Vector ℕ 34) 34 := #v[
  #v[0, 1, 2, 1, 2, 2, 3, 3, 3, 4, 1, 2, 2, 3, 2, 3, 4, 2, 3, 2, 3, 4, 3, 4, 4, 5, 5, 4, 4, 4, 5, 4, 5, 6],
  #v[1, 0, 1, 2, 3, 1, 2, 3, 2, 3, 2, 3, 2, 3, 1, 2, 3, 3, 4, 3, 4, 5, 3, 4, 5, 5, 6, 3, 4, 3, 4, 3, 4, 5],
  #v[2, 1, 0, 3, 4, 2, 2, 3, 1, 2, 3, 4, 3, 3, 2, 1, 2, 4, 5, 4, 5, 6, 4, 4, 5, 4, 5, 3, 4, 2, 3, 2, 3, 4],
  #v[1, 2, 3, 0, 1, 1, 2, 2, 3, 3, 2, 3, 3, 4, 3, 4, 5, 2, 3, 1, 2, 3, 3, 4, 3, 5, 4, 3, 3, 5, 6, 4, 4, 5],
  #v[2, 3, 4, 1, 0, 2, 2, 1, 3, 2, 3, 4, 4, 5, 4, 5, 6, 3, 3, 2, 1, 2, 4, 4, 2, 4, 3, 3, 2, 5, 5, 4, 3, 4],
  #v[2, 1, 2, 1, 2, 0, 1, 2, 2, 3, 3, 4, 3, 4, 2, 3, 4, 3, 4, 2, 3, 4, 4, 5, 4, 6, 5, 2, 3, 4, 5, 3, 4, 5],
  #v[3, 2, 2, 2, 2, 1, 0, 1, 1, 2, 4, 5, 4, 5, 3, 3, 4, 4, 5, 3, 3, 4, 5, 6, 3, 5, 4, 1, 2, 3, 4, 2, 3, 4],
  #v[3, 3, 3, 2, 1, 2, 1, 0, 2, 1, 4, 5, 5, 6, 4, 4, 5, 4, 4, 3, 2, 3, 5, 5, 2, 4, 3, 2, 1, 4, 4, 3, 2, 3],
  #v[3, 2, 1, 3, 3, 2, 1, 2, 0, 1, 4, 5, 4, 4, 3, 2, 3, 5, 6, 4, 4, 5, 5, 5, 4, 4, 4, 2, 3, 2, 3, 1, 2, 3],
  #v[4, 3, 2, 3, 2, 3, 2, 1, 1, 0, 5, 6, 5, 5, 4, 3, 4, 5, 5, 4, 3, 4, 6, 5, 3, 4, 3, 3, 2, 3, 3, 2, 1, 2],
  #v[1, 2, 3, 2, 3, 3, 4, 4, 4, 5, 0, 1, 1, 2, 2, 3, 3, 1, 2, 2, 3, 3, 2, 3, 4, 4, 4, 5, 5, 4, 4, 5, 6, 5],
  #v[2, 3, 4, 3, 4, 4, 5, 5, 5, 6, 1, 0, 2, 1, 3, 3, 2, 2, 1, 3, 3, 2, 3, 2, 4, 3, 3, 6, 5, 4, 3, 5, 5, 4],
  #v[2, 2, 3, 3, 4, 3, 4, 5, 4, 5, 1, 2, 0, 1, 1, 2, 2, 2, 3, 3, 4, 4, 1, 2, 5, 3, 4, 5, 6, 3, 3, 4, 5, 4],
  #v[3, 3, 3, 4, 5, 4, 5, 6, 4, 5, 2, 1, 1, 0, 2, 2, 1, 3, 2, 4, 4, 3, 2, 1, 4, 2, 3, 5, 5, 3, 2, 4, 4, 3],
  #v[2, 1, 2, 3, 4, 2, 3, 4, 3, 4, 2, 3, 1, 2, 0, 1, 2, 3, 4, 4, 5, 5, 2, 3, 6, 4, 5, 4, 5, 2, 3, 3, 4, 4],
  #v[3, 2, 1, 4, 5, 3, 3, 4, 2, 3, 3, 3, 2, 2, 1, 0, 1, 4, 4, 5, 6, 5, 3, 3, 5, 3, 4, 3, 4, 1, 2, 2, 3, 3],
  #v[4, 3, 2, 5, 6, 4, 4, 5, 3, 4, 3, 2, 2, 1, 2, 1, 0, 4, 3, 5, 5, 4, 3, 2, 4, 2, 3, 4, 4, 2, 1, 3, 3, 2],
  #v[2, 3, 4, 2, 3, 3, 4, 4, 5, 5, 1, 2, 2, 3, 3, 4, 4, 0, 1, 1, 2, 2, 1, 2, 3, 3, 3, 5, 4, 5, 4, 6, 5, 4],
  #v[3, 4, 5, 3, 3, 4, 5, 4, 6, 5, 2, 1, 3, 2, 4, 4, 3, 1, 0, 2, 2, 1, 2, 1, 3, 2, 2, 5, 4, 4, 3, 5, 4, 3],
  #v[2, 3, 4, 1, 2, 2, 3, 3, 4, 4, 2, 3, 3, 4, 4, 5, 5, 1, 2, 0, 1, 2, 2, 3, 2, 4, 3, 4, 3, 6, 5, 5, 4, 4],
  #v[3, 4, 5, 2, 1, 3, 3, 2, 4, 3, 3, 3, 4, 4, 5, 6, 5, 2, 2, 1, 0, 1, 3, 3, 1, 3, 2, 3, 2, 5, 4, 4, 3, 3],
  #v[4, 5, 6, 3, 2, 4, 4, 3, 5, 4, 3, 2, 4, 3, 5, 5, 4, 2, 1, 2, 1, 0, 3, 2, 2, 2, 1, 4, 3, 4, 3, 4, 3, 2],
  #v[3, 3, 4, 3, 4, 4, 5, 5, 5, 6, 2, 3, 1, 2, 2, 3, 3, 1, 2, 2, 3, 3, 0, 1, 4, 2, 3, 6, 5, 4, 3, 5, 5, 4],
  #v[4, 4, 4, 4, 4, 5, 6, 5, 5, 5, 3, 2, 2, 1, 3, 3, 2, 2, 1, 3, 3, 2, 1, 0, 3, 1, 2, 5, 4, 3, 2, 4, 4, 3],
  #v[4, 5, 5, 3, 2, 4, 3, 2, 4, 3, 4, 4, 5, 4, 6, 5, 4, 3, 3, 2, 1, 2, 4, 3, 0, 2, 1, 2, 1, 4, 3, 3, 2, 2],
  #v[5, 5, 4, 5, 4, 6, 5, 4, 4, 4, 4, 3, 3, 2, 4, 3, 2, 3, 2, 4, 3, 2, 2, 1, 2, 0, 1, 4, 3, 2, 1, 3, 3, 2],
  #v[5, 6, 5, 4, 3, 5, 4, 3, 4, 3, 4, 3, 4, 3, 5, 4, 3, 3, 2, 3, 2, 1, 3, 2, 1, 1, 0, 3, 2, 3, 2, 3, 2, 1],
  #v[4, 3, 3, 3, 3, 2, 1, 2, 2, 3, 5, 6, 5, 5, 4, 3, 4, 5, 5, 4, 3, 4, 6, 5, 2, 4, 3, 0, 1, 2, 3, 1, 2, 3],
  #v[4, 4, 4, 3, 2, 3, 2, 1, 3, 2, 5, 5, 6, 5, 5, 4, 4, 4, 4, 3, 2, 3, 5, 4, 1, 3, 2, 1, 0, 3, 3, 2, 1, 2],
  #v[4, 3, 2, 5, 5, 4, 3, 4, 2, 3, 4, 4, 3, 3, 2, 1, 2, 5, 4, 6, 5, 4, 4, 3, 4, 2, 3, 2, 3, 0, 1, 1, 2, 2],
  #v[5, 4, 3, 6, 5, 5, 4, 4, 3, 3, 4, 3, 3, 2, 3, 2, 1, 4, 3, 5, 4, 3, 3, 2, 3, 1, 2, 3, 3, 1, 0, 2, 2, 1],
  #v[4, 3, 2, 4, 4, 3, 2, 3, 1, 2, 5, 5, 4, 4, 3, 2, 3, 6, 5, 5, 4, 4, 5, 4, 3, 3, 3, 1, 2, 1, 2, 0, 1, 2],
  #v[5, 4, 3, 4, 3, 4, 3, 2, 2, 1, 6, 5, 5, 4, 4, 3, 3, 5, 4, 4, 3, 3, 5, 4, 2, 3, 2, 2, 1, 2, 2, 1, 0, 1],
  #v[6, 5, 4, 5, 4, 5, 4, 3, 3, 2, 5, 4, 4, 3, 4, 3, 2, 4, 3, 4, 3, 2, 4, 3, 2, 2, 1, 3, 2, 2, 1, 2, 1, 0]
]

def row (i : VertexIndex) : Collection := (vertexTable[i]).toFinset
def neighbors (i : VertexIndex) := neighborTable[i]
def d (i j : VertexIndex) := distanceTable[i][j]

private theorem rowLabels : ∀ i, row i ⊆ labels.toFinset := by
  intro i
  fin_cases i <;> decide +kernel
private theorem rowWeakFast : ∀ i, ∀ a ∈ row i, ∀ b ∈ row i, fastSeparated a b = true := by
  intro i
  fin_cases i <;> decide +kernel

private theorem rowWeak (i : VertexIndex) : Weak (row i) := by
  intro a ha b hb
  rw [← fast_correct a (List.mem_toFinset.mp (rowLabels i ha))
    b (List.mem_toFinset.mp (rowLabels i hb))]
  exact rowWeakFast i a ha b hb

private theorem saturatedFast : ∀ i, ∀ a ∈ labels, a ∉ row i →
    ∃ b ∈ row i, fastSeparated a b = false := by
  intro i
  fin_cases i <;> decide +kernel

private theorem saturated (i : VertexIndex) (a : ℕ) (ha : a ∈ labels) (hout : a ∉ row i) :
    ∃ b ∈ row i, separated a b = false := by
  obtain ⟨b,hb,he⟩ := saturatedFast i a ha hout
  exact ⟨b,hb, (fast_correct a ha b (List.mem_toFinset.mp (rowLabels i hb))).symm.trans he⟩

theorem maximal_row (i : VertexIndex) : Maximal (row i) := by
  refine ⟨rowLabels i, rowWeak i, ?_⟩
  intro D within weak sub
  apply Finset.Subset.antisymm sub
  intro a ha
  by_contra h
  obtain ⟨b,hb,hbad⟩ := saturated i a (List.mem_toFinset.mp (within ha)) h
  exact Bool.noConfusion (hbad.symm.trans (weak a ha b (sub hb)))

private theorem leafCheck :
    (leaves mutableLabels []).all (fun l =>
      (List.finRange 34).any fun i => (frozen ++ l).all (· ∈ vertexTable[i])) = true := by decide +kernel

theorem maximal_iff_row (S : Collection) : Maximal S ↔ ∃ i : VertexIndex, S = row i := by
  constructor
  · intro ⟨legal,weak,maximal⟩
    have start : ∀ x ∈ S, x ∈ frozen ∨ x ∈ [] ∨ x ∈ mutableLabels := by
      intro x hx
      have h := List.mem_toFinset.mp (legal hx)
      by_cases hf : x ∈ frozen <;> simp [mutableLabels,h,hf]
    obtain ⟨l,hl,hs⟩ := coveredByLeaf S weak legal mutableLabels [] (by simp) start
    obtain ⟨j,_,hcover⟩ := List.any_eq_true.mp (List.all_eq_true.mp leafCheck l hl)
    refine ⟨j, maximal (row j) (rowLabels j) (rowWeak j) ?_⟩
    intro x hx
    have hxv := List.all_eq_true.mp hcover x (List.mem_append.mpr (hs x hx))
    exact List.mem_toFinset.mpr (of_decide_eq_true hxv)
  · rintro ⟨i,rfl⟩
    exact maximal_row i

private theorem squareCheck : ∀ i,
    (successors (row i)).toFinset = ((neighbors i).map row).toFinset := by
  intro i
  fin_cases i <;> decide +kernel

theorem square_iff_neighbor (i : VertexIndex) (T : Collection) :
    SquareMove (row i) T ↔ ∃ j ∈ neighbors i, row j = T := by
  unfold SquareMove
  rw [← List.mem_toFinset, squareCheck, List.mem_toFinset, List.mem_map]

private theorem zeroCheck : ∀ i j, d i j = 0 ↔ i = j := by
  intro i
  fin_cases i <;> decide +kernel
private theorem upperCheck : ∀ i j, d i j ≤ 6 := by
  intro i
  fin_cases i <;> decide +kernel
private theorem edgeCheck : ∀ i j, ∀ k ∈ neighbors i, d i j ≤ d k j + 1 := by
  intro i
  fin_cases i <;> decide +kernel
private theorem descentCheck : ∀ i j, i ≠ j →
    ∃ k ∈ neighbors i, d i j = d k j + 1 := by
  intro i
  fin_cases i <;> decide +kernel

/-- A walk consisting of exactly the indicated number of legal square moves. -/
inductive Walk : ℕ → Collection → Collection → Prop where
  | nil (C) : Walk 0 C C
  | step {n C D E} : SquareMove C D → Walk n D E → Walk (n+1) C E

/-- Exact shortest-path distance. -/
def AtDistance (C D : Collection) (n : ℕ) : Prop :=
  Walk n C D ∧ ∀ m, Walk m C D → n ≤ m

private theorem rowInjective : Function.Injective row := by
  have h : ∀ i j : VertexIndex, row i = row j → i = j := by
    intro i
    fin_cases i <;> decide +kernel
  exact fun _ _ => h _ _

private theorem walkLower {n C D} (w : Walk n C D) :
    ∀ i j, C = row i → D = row j → d i j ≤ n := by
  induction w with
  | nil C =>
    intro i j hi hj
    have eq := rowInjective (hi.symm.trans hj)
    exact Nat.le_of_eq ((zeroCheck i j).mpr eq)
  | step edge _ ih =>
    intro i j hi hj
    rw [hi] at edge
    obtain ⟨k,hk,he⟩ := (square_iff_neighbor _ _).mp edge
    exact (edgeCheck i j k hk).trans (Nat.succ_le_succ (ih k j he.symm hj))

private theorem walkUpper (i j : VertexIndex) : Walk (d i j) (row i) (row j) := by
  by_cases eq : i = j
  · subst j
    rw [(zeroCheck i i).mpr rfl]
    exact .nil _
  · obtain ⟨k,hk,down⟩ := descentCheck i j eq
    rw [down]
    exact .step ((square_iff_neighbor _ _).mpr ⟨k,hk,rfl⟩) (walkUpper k j)
termination_by d i j
decreasing_by omega

theorem row_distance (i j : VertexIndex) : AtDistance (row i) (row j) (d i j) :=
  ⟨walkUpper i j, fun _ w => walkLower w i j rfl rfl⟩

/-- Bitwise complementation of each face relative to the six boundary points. -/
def complement (C : Collection) : Collection := C.image (fun t => 63 ^^^ t)

def X : Collection := frozen.toFinset ∪ {21,22,25,37}
def Y : Collection := frozen.toFinset ∪ {11,42,44,50}

private theorem witnessRows : X = row 22 ∧ Y = row 9 := by decide +kernel

theorem witness_distance : AtDistance X Y 6 := by
  rw [witnessRows.1, witnessRows.2]
  exact row_distance 22 9

theorem witness_noncomplementary : Y ≠ complement X := by decide +kernel

/-- Every pair has a shortest walk of length at most six. -/
theorem global_bound (C D : Collection) (hC : Maximal C) (hD : Maximal D) :
    ∃ m ≤ 6, AtDistance C D m := by
  obtain ⟨i,rfl⟩ := (maximal_iff_row C).mp hC
  obtain ⟨j,rfl⟩ := (maximal_iff_row D).mp hD
  exact ⟨d i j, upperCheck i j, row_distance i j⟩

/-- The diameter is an attained bound on shortest-path lengths. -/
def HasDiameter (n : ℕ) : Prop :=
  (∀ C D, Maximal C → Maximal D → ∃ m ≤ n, AtDistance C D m) ∧
    ∃ C D, Maximal C ∧ Maximal D ∧ AtDistance C D n

theorem six_strand_counterexample :
    HasDiameter 6 ∧ Maximal X ∧ Maximal Y ∧ AtDistance X Y 6 ∧ Y ≠ complement X := by
  have hX : Maximal X := witnessRows.1 ▸ maximal_row 22
  have hY : Maximal Y := witnessRows.2 ▸ maximal_row 9
  exact ⟨⟨global_bound, X, Y, hX, hY, witness_distance⟩,
    hX, hY, witness_distance, witness_noncomplementary⟩

#print axioms maximal_iff_row
#print axioms square_iff_neighbor
#print axioms row_distance
#print axioms witness_distance
#print axioms witness_noncomplementary
#print axioms global_bound
#print axioms six_strand_counterexample

end WellmanPlabic66
