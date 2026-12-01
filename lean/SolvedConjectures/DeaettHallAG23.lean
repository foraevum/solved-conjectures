module

public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A rational certificate for the affine Steiner triple system on nine points

The twelve line vertices come first, in lexicographic order. Point label
`3 * a + b` denotes the point `(a,b)` in the affine plane over the field
of three elements.
-/

namespace DeaettHallAG23

open Matrix
open scoped Matrix

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

abbrev Vertex := Fin 21
abbrev Line := Fin 12
abbrev Point := Fin 9
abbrev Row := Fin 15

/-- Point labels on the twelve lines in lexicographic order. -/
def lines : Array (Array Nat) :=
  #[#[0,1,2], #[0,3,6], #[0,4,8], #[0,5,7], #[1,3,8], #[1,4,7],
    #[1,5,6], #[2,3,7], #[2,4,6], #[2,5,8], #[3,4,5], #[6,7,8]]

def incident (l : Line) (p : Point) : Prop :=
  let a := lines[l.val]!
  p.val = a[0]! ∨ p.val = a[1]! ∨ p.val = a[2]!

/-- Each line is indexed by its direction and intercept. Direction 3 gives
a vertical line; in directions 0, 1, 2 the equation is y = slope * x + intercept
over the field of three elements. -/
def lineParameters : Array (Nat × Nat) :=
  #[(3,0), (0,0), (1,0), (2,0), (2,1), (0,1),
    (1,1), (1,2), (2,2), (0,2), (3,1), (3,2)]

theorem affine_incidence : ∀ (l : Line) (p : Point),
    incident l p ↔
      let (m,b) := lineParameters[l.val]!
      if m = 3 then p.val / 3 = b else p.val % 3 = (m * (p.val / 3) + b) % 3 := by
  unfold incident
  decide +kernel

theorem all_affine_lines : ∀ (m : Fin 4) (b : Fin 3),
    ∃! l : Line, lineParameters[l.val]! = (m.val,b.val) := by
  unfold ExistsUnique
  decide

#print axioms affine_incidence
#print axioms all_affine_lines

/-- The bipartite incidence relation on line-first vertex labels. -/
def Adjacent (i j : Vertex) : Prop :=
  if hi : i.val < 12 then
    if hj : 12 ≤ j.val then incident ⟨i.val, hi⟩ ⟨j.val - 12, by omega⟩ else False
  else if hj : j.val < 12 then incident ⟨j.val, hj⟩ ⟨i.val - 12, by omega⟩ else False

instance (i j : Vertex) : Decidable (Adjacent i j) := by
  unfold Adjacent incident
  split <;> split <;> infer_instance

def readMatrix {m n : Nat} (a : Array (Array ℚ)) : Matrix (Fin m) (Fin n) ℚ :=
  fun i j => (a[i.val]!)[j.val]!

/-- The rational symmetric certificate, with diagonal line and point blocks. -/
def labMatrix : Matrix (Fin 21) (Fin 21) ℚ := readMatrix #[
  #[3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, -1, 0, 0, 0, 0, 0, 0],
  #[0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 1, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 1],
  #[0, 0, 0, 1/5, 0, 0, 0, 0, 0, 0, 0, 0, 1/5, 0, 0, 0, 0, -1, 0, -1, 0],
  #[0, 0, 0, 0, 1/3, 0, 0, 0, 0, 0, 0, 0, 0, 1/3, 0, -1, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, -3, 0, 0, 5, 0],
  #[0, 0, 0, 0, 0, 0, 5/3, 0, 0, 0, 0, 0, 0, 5/3, 0, 0, 0, -1, -5, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1/3, 0, 0, 0, 0, 0, 1/3, 0, 1, 0, -1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1/7, 0, 0, 0, 0, 1/7, 0, 0, -1, 0, 0, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/5, 0, 0, 0, 0, 1/5, -1, -1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5/3, 0, 0, 0, 0, 0, 0, 5/3, 1, 5],
  #[3, 2, 1, 1/5, 0, 0, 0, 0, 0, 0, 0, 0, 46/5, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3, 0, 0, 0, 1/3, 15, 5/3, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0],
  #[-1, 0, 0, 0, 0, 0, 0, 1, 1/3, 1/7, 0, 0, 0, 0, 59/21, 0, 0, 0, 0, 0, 0],
  #[0, 2, 0, 0, -1, 0, 0, 1, 0, 0, 1/5, 0, 0, 0, 0, 41/5, 0, 0, 0, 0, 0],
  #[0, 0, 3, 0, 0, -3, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 113/5, 0, 0, 0, 0],
  #[0, 0, 0, -1, 0, 0, -1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 133/5, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, -5, 0, -1, 0, 0, 5/3, 0, 0, 0, 0, 0, 0, 151/6, 0, 0],
  #[0, 0, 0, -1, 0, 5, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 199/15, 0],
  #[0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 35]]

/-- The columns in a rational orthogonal basis with squared lengths given by weights. -/
def coordinates : Matrix (Fin 15) (Fin 21) ℚ := readMatrix #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1/3, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1/2, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 1],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -5, 0, -5, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -3, 0, 0, 0, 0, 3],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1/5, 0, 0, 1/3, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -3/5, -3, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, -3, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -7, 0, 0, 7],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, -5, -5, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3/5, 3],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0, 1, 0, 2, 0, -2, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, 1, 1, -1, -1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 2, -2, 2, 0, -2]]

/-- An explicit right inverse of the coordinate matrix. -/
def coordinateSection : Matrix (Fin 21) (Fin 15) ℚ := readMatrix #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5/3, -2/3, 2],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2/3, -2/3, 1],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -2/3, -2/3, 1],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 8/3, -1/3, -3],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1/3, -1/3, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1/3, -1/3, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2/3, 2/3, -1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/3, 1/3, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def weights (i : Row) : ℚ := (#[3, 2, 1, 1/5, 1/3, 15, 5/3, 1, 1/3, 1/7, 1/5, 5/3, 1, 1, 1] : Array ℚ)[i.val]!

/-- A rational Euclidean factor for a second incidence matrix. -/
def factor : Matrix (Fin 15) (Fin 21) ℚ := readMatrix #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 2, 0, 2, 0, -3, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, 1, 1, -2, -1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 3, -2, 1, 0, -2],
  #[0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 0, 0, 0, 1/2, 0, 1/2, 1, 0, -1, 0, -2, 0],
  #[0, 0, 0, 1/2, 0, 0, 0, -1/2, 0, 0, 0, 0, 1/2, 0, -1/2, -1, 0, -1, 0, -6, 0],
  #[0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 1, 4, 0, 1, -1, 0, 1/5, 8/5, 0],
  #[0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 2, -2, 0, 2, 1/2, 0, 2/5, -4/5, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1/3, 0, 4/3, 2],
  #[1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9/14, 0, 1/2, 1/2, -1/14, 9/14, -3/2, -9/2, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1/3, 1/3, 0, 0, 0, 0, 2/3, 0, 2/3, -7/3, -2/3, 0, 7/3],
  #[0, 0, 1, 0, 0, 0, 0, 0, 1/3, -2/21, 0, 0, 1, 0, 5/21, 0, 17/3, 2/3, -2/3, 0, 1/21],
  #[0, 0, -2/5, 0, 3/5, 0, 0, 0, 1/3, -2/21, 0, 0, -2/5, 3/5, 5/21, -3, -4/3, 2/3, -2/3, 0, 1/21],
  #[3/2, 0, -2/5, 0, -2/5, 0, 0, 0, 1/3, -2/21, -1/14, 0, 11/10, 11/10, 1/42, 27/14, -7/6, 7/6, -2/3, 0, -34/21],
  #[3/2, 0, 1/5, 0, 1/5, 0, 1, 0, -1/6, 1/21, -1/14, -1/2, 17/10, 27/10, -1/3, -15/14, 5/6, -1/6, -7/6, -2/3, -4/21],
  #[-3/2, 0, -1/5, 0, -1/5, 0, 1, 0, 1/6, -1/21, 1/14, -1/2, -17/10, -7/10, 1/3, 15/14, -5/6, -1/2, -11/6, -2/3, -38/21]]

/-- A rational right inverse of the Euclidean factor. -/
def factorSection : Matrix (Fin 21) (Fin 15) ℚ := readMatrix #[
  #[-1/2, -1, 1/2, 0, 0, 0, 0, 0, 1/14, 0, 0, 0, 3/14, 3/14, -3/14],
  #[-3/4, -1/2, 1, 0, 0, 1/5, 2/5, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-1/4, -1/2, 1/2, 0, 0, 0, 0, 0, 0, 0, 5/7, -2/7, -2/7, 1/7, -1/7],
  #[-1/4, -1/2, 1/2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[9/4, -1/2, -5/2, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2/3, 1/3, -1/3],
  #[-1/4, -1/2, 0, 0, 0, 1/5, -1/10, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-1/4, -1/2, 0, 0, 0, 0, 0, 1/3, 0, 0, 0, 0, 0, 1/3, 1/3],
  #[-1, 0, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2/3, 2/3, 2/3, 2/3, -1/3, 1/3],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 7/3, -2/3, -2/3, -2/3, 1/3, -1/3],
  #[-1/2, 0, 1/2, 0, 0, 0, 0, 0, 3/2, 0, 0, 0, -1/6, -1/6, 1/6],
  #[0, 0, 0, 0, 0, 0, 0, 2/3, 0, 0, 0, 0, 0, -1/3, -1/3],
  #[1/4, 1/2, -1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1/4, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1/2, 0, -1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The second rational incidence matrix, admitting a rational Euclidean factor. -/
def alternateMatrix : Matrix (Fin 21) (Fin 21) ℚ := readMatrix #[
  #[7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, -1, 0, 0, 0, 0, 0, 0],
  #[0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 5, 0, 0, 1, 0, 0],
  #[0, 0, 7/5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7/5, 0, 0, 0, 7, 0, 0, 0, 1],
  #[0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, -1, 0, -4, 0],
  #[0, 0, 0, 0, 3/5, 0, 0, 0, 0, 0, 0, 0, 0, 3/5, 0, -3, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, -5, 0, 0, 8, 0],
  #[0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, -1, -3, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 1/2, 1, 0, 0, 0, 2, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 1/2, 0, 1, 0, -1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1/7, 0, 0, 0, 0, 1/7, 0, 0, -1, 0, 0, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3/7, 0, 0, 0, 0, 3/7, -1, -3, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3/2, 0, 0, 0, 0, 0, 0, 3/2, 2, 3],
  #[7, 5, 7/5, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 229/10, 0, 0, 0, 0, 0, 0, 0, 0],
  #[7, 0, 0, 0, 3/5, 20, 3, 0, 0, 0, 0, 0, 0, 198/5, 0, 0, 0, 0, 0, 0, 0],
  #[-1, 0, 0, 0, 0, 0, 0, 1/2, 1/2, 1/7, 0, 0, 0, 0, 16/7, 0, 0, 0, 0, 0, 0],
  #[0, 5, 0, 0, -3, 0, 0, 1, 0, 0, 3/7, 0, 0, 0, 0, 192/7, 0, 0, 0, 0, 0],
  #[0, 0, 7, 0, 0, -5, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 607/12, 0, 0, 0, 0],
  #[0, 0, 0, -1, 0, 0, -1, 0, 0, -1, -3, 0, 0, 0, 0, 0, 0, 118/3, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, -3, 0, -1, 0, 0, 3/2, 0, 0, 0, 0, 0, 0, 87/10, 0, 0],
  #[0, 0, 0, -4, 0, 8, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 883/15, 0],
  #[0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 512/21]]

/-- Evaluate a rectangular family of finite checks using its entrywise decisions. -/
private theorem checkedEntries {m n : Nat} (P : Fin m → Fin n → Prop)
    (d : ∀ i j, Decidable (P i j))
    (h : @decide (∀ i j, P i j) (@Nat.decidableForallFin m _
      (fun i => @Nat.decidableForallFin n _ (d i))) = true) : ∀ i j, P i j :=
  @of_decide_eq_true _ _ h

/-- The simple incidence graph on the twelve affine lines and nine points. -/
def incidenceGraph : SimpleGraph Vertex where
  Adj := Adjacent
  symm := ⟨by
    have h : ∀ i j : Vertex, Adjacent i j → Adjacent j i := by
      refine checkedEntries _ (fun _ _ => ?_) ?_
      · infer_instance
      · decide +kernel
    exact h⟩
  loopless := ⟨by exact (by decide +kernel : ∀ i : Vertex, ¬ Adjacent i i)⟩

@[simp] theorem incidenceGraph_adj (i j : Vertex) :
    incidenceGraph.Adj i j ↔ Adjacent i j := Iff.rfl

#print axioms incidenceGraph_adj

private theorem coordinate_section : coordinates * coordinateSection = 1 := by
  apply Matrix.ext
  refine checkedEntries _ (fun _ _ => ?_) ?_
  · infer_instance
  · decide +kernel

theorem lab_decomposition :
    labMatrix = coordinatesᵀ * diagonal weights * coordinates := by
  have h : ∀ i j, labMatrix i j = ∑ k, (coordinates k i * weights k) * coordinates k j := by
    refine checkedEntries _ (fun _ _ => ?_) ?_
    · infer_instance
    · decide +kernel
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  exact h i j

theorem alternate_decomposition : alternateMatrix = factorᵀ * factor := by
  apply Matrix.ext
  refine checkedEntries _ (fun _ _ => ?_) ?_
  · infer_instance
  · decide +kernel

private theorem factor_section : factor * factorSection = 1 := by
  apply Matrix.ext
  refine checkedEntries _ (fun _ _ => ?_) ?_
  · infer_instance
  · decide +kernel

theorem lab_support : ∀ i j, i ≠ j → (labMatrix i j ≠ 0 ↔ Adjacent i j) := by
  refine checkedEntries _ (fun _ _ => ?_) ?_
  · infer_instance
  · decide +kernel

theorem alternate_support : ∀ i j, i ≠ j → (alternateMatrix i j ≠ 0 ↔ Adjacent i j) := by
  refine checkedEntries _ (fun _ _ => ?_) ?_
  · infer_instance
  · decide +kernel

private theorem weights_positive : ∀ i, 0 < weights i := by decide +kernel

theorem lab_psd : labMatrix.PosSemidef := by
  rw [lab_decomposition]
  simpa using (Matrix.PosSemidef.diagonal (fun i => (weights_positive i).le)).conjTranspose_mul_mul_same coordinates

theorem lab_symmetric : labMatrixᵀ = labMatrix := by
  simpa using lab_psd.isHermitian.eq

theorem alternate_psd : alternateMatrix.PosSemidef := by
  rw [alternate_decomposition]
  simpa using Matrix.posSemidef_conjTranspose_mul_self factor

theorem alternate_symmetric : alternateMatrixᵀ = alternateMatrix := by
  simpa using alternate_psd.isHermitian.eq

#print axioms lab_symmetric
#print axioms alternate_symmetric

private theorem rank_of_section {A : Matrix Row Vertex ℚ} {S : Matrix Vertex Row ℚ}
    (h : A * S = 1) : A.rank = 15 := by
  apply Nat.le_antisymm A.rank_le_height
  simpa [h, Matrix.rank_one] using Matrix.rank_mul_le_left A S

theorem alternate_rank : alternateMatrix.rank = 15 := by
  rw [alternate_decomposition, Matrix.rank_transpose_mul_self, rank_of_section factor_section]

/-- Restriction to the section recovers the full diagonal form. -/
theorem compressed_lab : coordinateSectionᵀ * labMatrix * coordinateSection = diagonal weights := by
  rw [lab_decomposition]
  calc
    _ = (coordinates * coordinateSection)ᵀ * diagonal weights *
        (coordinates * coordinateSection) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by simp [coordinate_section]

theorem lab_rank : labMatrix.rank = 15 := by
  have hs := compressed_lab
  have hd : (diagonal weights).rank = 15 := by
    rw [Matrix.rank_diagonal]
    have h : ∀ i, weights i ≠ 0 := fun i => (weights_positive i).ne'
    simp [h]
  apply Nat.le_antisymm
  · rw [lab_decomposition]
    exact (Matrix.rank_mul_le_right _ _).trans coordinates.rank_le_height
  · rw [← hd, ← hs]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

#print axioms lab_decomposition
#print axioms lab_rank
#print axioms lab_psd
#print axioms lab_support
#print axioms alternate_decomposition
#print axioms alternate_rank
#print axioms alternate_psd
#print axioms alternate_support


/-- The original certificate does not have a rational Euclidean factor of height fifteen. -/
theorem lab_no_rational_factor : ¬ ∃ B : Matrix Row Vertex ℚ, labMatrix = Bᵀ * B := by
  rintro ⟨B, h⟩
  let C := B * coordinateSection
  have hc : Cᵀ * C = diagonal weights := by
    rw [← compressed_lab, h]
    simp only [C, Matrix.transpose_mul, Matrix.mul_assoc]
  have hd := congrArg Matrix.det hc
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hd
  have hw : (∏ i, weights i) = 10 / 63 := by decide +kernel
  rw [hw] at hd
  have hn : ¬ IsSquare (10 / 63 : ℚ) := by norm_num
  exact hn ⟨C.det, hd.symm⟩

section ScalarExtension

open scoped ComplexOrder

/-- Entrywise scalar extension of the rational certificate. -/
def castMatrix (K : Type*) [Field K] [CharZero K] {m n : Type*} (A : Matrix m n ℚ) :
    Matrix m n K := A.map (Rat.castHom K)

variable {K : Type*} [RCLike K]

private theorem cast_transpose {m n : Type*} (A : Matrix m n ℚ) :
    castMatrix K Aᵀ = (castMatrix K A)ᴴ := by
  ext i j
  simp [castMatrix, Matrix.conjTranspose_apply, Matrix.transpose_apply]

private theorem cast_product {m n k : Type*} [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) :
    castMatrix K (A * B) = castMatrix K A * castMatrix K B :=
  Matrix.map_mul

private theorem cast_one : castMatrix K (1 : Matrix Row Row ℚ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem alternate_gram_over :
    castMatrix K alternateMatrix = (castMatrix K factor)ᴴ * castMatrix K factor := by
  rw [alternate_decomposition, cast_product, cast_transpose]

theorem alternate_psd_over : (castMatrix K alternateMatrix).PosSemidef := by
  rw [alternate_gram_over]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem alternate_rank_over : (castMatrix K alternateMatrix).rank = 15 := by
  rw [alternate_gram_over, Matrix.rank_conjTranspose_mul_self]
  have h := congrArg (castMatrix K) factor_section
  rw [cast_product, cast_one] at h
  apply Nat.le_antisymm (Matrix.rank_le_height _)
  simpa [h, Matrix.rank_one] using Matrix.rank_mul_le_left (castMatrix K factor) (castMatrix K factorSection)

theorem alternate_support_over (i j : Vertex) (h : i ≠ j) :
    (castMatrix K alternateMatrix i j ≠ 0 ↔ Adjacent i j) := by
  simpa [castMatrix] using (alternate_support i j h)

private theorem cast_diagonal :
    castMatrix K (diagonal weights) = diagonal (fun i => (weights i : K)) :=
  Matrix.diagonal_map (map_zero (Rat.castHom K))

private theorem cast_weights_nonneg (i : Row) : (0 : K) ≤ (weights i : K) := by
  have h : (0 : ℝ) ≤ (weights i : ℝ) := by exact_mod_cast (weights_positive i).le
  simpa using (RCLike.ofReal_nonneg.mpr h : (0 : K) ≤ ((weights i : ℝ) : K))

theorem lab_psd_over : (castMatrix K labMatrix).PosSemidef := by
  rw [lab_decomposition, cast_product, cast_product, cast_transpose, cast_diagonal]
  exact (Matrix.PosSemidef.diagonal cast_weights_nonneg).conjTranspose_mul_mul_same _

theorem lab_rank_over : (castMatrix K labMatrix).rank = 15 := by
  have hs := congrArg (castMatrix K) compressed_lab
  rw [cast_product, cast_product, cast_diagonal] at hs
  have hd : (diagonal (fun i => (weights i : K))).rank = 15 := by
    classical
    rw [Matrix.rank_diagonal]
    have h (i : Row) : (weights i : K) ≠ 0 := by exact_mod_cast (weights_positive i).ne'
    simp [h]
  apply Nat.le_antisymm
  · rw [lab_decomposition, cast_product]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height _)
  · rw [← hd, ← hs]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem lab_support_over (i j : Vertex) (h : i ≠ j) :
    (castMatrix K labMatrix i j ≠ 0 ↔ Adjacent i j) := by
  simpa [castMatrix] using (lab_support i j h)

/-- A Euclidean factor of the original matrix over the reals. -/
noncomputable def labRealFactor : Matrix Row Vertex ℝ :=
  diagonal (fun i => Real.sqrt (weights i : ℝ)) * castMatrix ℝ coordinates

theorem lab_real_gram : castMatrix ℝ labMatrix = labRealFactorᵀ * labRealFactor := by
  let D := diagonal (fun i => Real.sqrt (weights i : ℝ))
  have hD : D * D = diagonal (fun i => (weights i : ℝ)) := by
    rw [show D * D = diagonal (fun i => Real.sqrt (weights i : ℝ) * Real.sqrt (weights i : ℝ))
      from Matrix.diagonal_mul_diagonal _ _]
    congr 1
    funext i
    exact Real.mul_self_sqrt (cast_weights_nonneg (K := ℝ) i)
  rw [lab_decomposition, cast_product, cast_product, cast_transpose, cast_diagonal, ← hD]
  simp only [labRealFactor, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.conjTranspose_eq_transpose_of_trivial, D, Matrix.mul_assoc]

end ScalarExtension

#print axioms lab_real_gram

#print axioms lab_no_rational_factor
#print axioms lab_rank_over
#print axioms lab_psd_over
#print axioms lab_support_over
#print axioms alternate_gram_over
#print axioms alternate_rank_over
#print axioms alternate_psd_over
#print axioms alternate_support_over

end DeaettHallAG23

/-! ## Lower bound -/

namespace DeaettHallAG23

open scoped InnerProductSpace Matrix
open Matrix

/-- The three point labels in increasing order on a given line. -/
def triple (l : Line) (i : Fin 3) : Point :=
  ⟨(lines[l.val]!)[i.val]! % 9, Nat.mod_lt _ (by decide)⟩

private instance (l : Line) (p : Point) : Decidable (incident l p) := by
  unfold incident
  infer_instance

private theorem triple_mem : ∀ l i, incident l (triple l i) := by decide
private theorem triple_distinct : ∀ l i j, i ≠ j → triple l i ≠ triple l j := by decide

private theorem unique_common_line : ∀ (l k : Line) (i j : Fin 3), i ≠ j → k ≠ l →
    ¬ (incident k (triple l i) ∧ incident k (triple l j)) := by decide

/-- Every binary coloring has a monochromatic affine line. -/
theorem monochromatic_line (c : Point → Bool) :
    ∃ l : Line, c (triple l 0) = c (triple l 1) ∧ c (triple l 1) = c (triple l 2) := by
  have h : ∀ a b d e f g h i j : Bool,
      let C : Point → Bool := ![a,b,d,e,f,g,h,i,j]
      ∃ l : Line, C (triple l 0) = C (triple l 1) ∧ C (triple l 1) = C (triple l 2) := by
    decide
  have e : c = ![c 0,c 1,c 2,c 3,c 4,c 5,c 6,c 7,c 8] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact h (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)

private theorem three_products (a b c : ℝ) (h₁ : a*b < 0) (h₂ : b*c < 0) (h₃ : c*a < 0) : False := by
  have hn := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h₁ h₂) h₃
  nlinarith [sq_nonneg (a*b*c)]

/-- A representation using twelve line coordinates and two real residual
coordinates would induce a binary coloring with no monochromatic line. -/
private theorem coordinates_impossible (A : Line → Point → ℝ) (x y : Point → ℝ)
    (hs : ∀ l p, A l p ≠ 0 ↔ incident l p)
    (ho : ∀ p q, p ≠ q → (∑ l, A l p * A l q) + x p*x q + y p*y q = 0) : False := by
  classical
  let s (p : Point) : ℝ := if x p < 0 then -1 else 1
  have sn (p : Point) : s p ≠ 0 := by dsimp [s]; split <;> norm_num
  have sx (p : Point) : 0 ≤ s p * x p := by
    dsimp [s]
    split <;> rename_i h
    · simpa using h.le
    · simpa using le_of_not_gt h
  let color (p : Point) : Bool := decide (0 ≤ s p * y p)
  obtain ⟨l, h₁, h₂⟩ := monochromatic_line color
  let a (i : Fin 3) := s (triple l i) * A l (triple l i)
  have pair (i j : Fin 3) (hij : i ≠ j) (hc : color (triple l i) = color (triple l j)) :
      a i * a j < 0 := by
    let p := triple l i
    let q := triple l j
    have hy : 0 ≤ (s p * y p) * (s q * y q) := by
      change decide (0 ≤ s p * y p) = decide (0 ≤ s q * y q) at hc
      simp only [decide_eq_decide] at hc
      by_cases h : 0 ≤ s p*y p
      · exact mul_nonneg h (hc.mp h)
      · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (le_of_not_ge (mt hc.mpr h))
    have hz := ho p q (triple_distinct l i j hij)
    have he : (∑ k, A k p * A k q) = A l p * A l q := by
      apply Finset.sum_eq_single l
      · intro k _ hk
        have hk' := unique_common_line l k i j hij hk
        by_cases hp : A k p = 0
        · simp [hp]
        · have hq : A k q = 0 := by
            by_contra hq
            exact hk' ⟨(hs k p).mp hp, (hs k q).mp hq⟩
          simp [hq]
      · simp
    rw [he] at hz
    have ha : a i * a j ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sn _) ((hs l p).mpr (triple_mem l i)))
        (mul_ne_zero (sn _) ((hs l q).mpr (triple_mem l j)))
    apply lt_of_le_of_ne _ ha
    change (s p * A l p) * (s q * A l q) ≤ 0
    nlinarith only [mul_nonneg (sx p) (sx q), hy, congrArg (fun z => s p * s q * z) hz]
  exact three_products _ _ _ (pair 0 1 (by decide) h₁) (pair 1 2 (by decide) h₂)
    (pair 2 0 (by decide) (h₁.trans h₂).symm)

#print axioms monochromatic_line

end DeaettHallAG23

namespace DeaettHallAG23

open scoped InnerProductSpace Matrix MatrixOrder ComplexOrder
open Matrix

private def lv (l : Line) : Vertex := ⟨l.val, by omega⟩
private def pv (p : Point) : Vertex := ⟨12 + p.val, by omega⟩

private theorem lv_pv_ne : ∀ l p, lv l ≠ pv p := by decide
private theorem adj_lp : ∀ l p, Adjacent (lv l) (pv p) ↔ incident l p := by decide
private theorem adj_ll : ∀ l k, ¬ Adjacent (lv l) (lv k) := by decide
private theorem adj_pp : ∀ p q, ¬ Adjacent (pv p) (pv q) := by decide
private theorem line_has_point : ∀ l, ∃ p, incident l p := by decide

private def ExcludedCoordinates (K : Type*) [RCLike K] : Prop :=
  ∀ (A : Line → Point → K) (x y : Point → K),
    (∀ l p, A l p ≠ 0 ↔ incident l p) →
    (∀ p q, p ≠ q → (∑ l, star (A l p) * A l q) + star (x p)*x q + star (y p)*y q = 0) → False

private theorem no_fourteen {K E : Type*} [RCLike K] (blocked : ExcludedCoordinates K) [NormedAddCommGroup E] [InnerProductSpace K E]
    (dim : Module.finrank K E = 14) [FiniteDimensional K E]
    (v : Vertex → E) (faithful : ∀ i j, i ≠ j → (⟪v i, v j⟫_K ≠ 0 ↔ Adjacent i j)) :
    False := by
  classical
  have ln (l : Line) : v (lv l) ≠ 0 := by
    obtain ⟨p,hp⟩ := line_has_point l
    have hh := (faithful _ _ (lv_pv_ne l p)).mpr ((adj_lp l p).mpr hp)
    intro he
    simp [he] at hh
  let u (l : Line) := ((‖v (lv l)‖ : K)⁻¹ : K) • v (lv l)
  have ortho : Orthonormal K u := by
    constructor
    · exact fun l => norm_smul_inv_norm (ln l)
    · intro l k h
      have hn : lv l ≠ lv k := fun he => h (Fin.ext (congrArg (fun i : Vertex => i.val) he))
      have hz : ⟪v (lv l), v (lv k)⟫_K = 0 := by
        by_contra hh
        exact adj_ll l k ((faithful _ _ hn).mp hh)
      simp [u, inner_smul_left, inner_smul_right, hz]
  let S : Set (Line ⊕ Fin 2) := Set.range Sum.inl
  let w : Line ⊕ Fin 2 → E := Sum.elim u (fun _ => 0)
  have hw : Orthonormal K (S.domRestrict w) := by
    constructor
    · rintro ⟨_,l,rfl⟩
      exact ortho.1 l
    · rintro ⟨_,l,rfl⟩ ⟨_,k,rfl⟩ h
      change ⟪u l, u k⟫_K = 0
      apply ortho.inner_eq_zero
      exact fun he => h (Subtype.ext (congrArg Sum.inl he))
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simpa using dim : Module.finrank K E = Fintype.card (Line ⊕ Fin 2)) hw
  let coeff (i : Line ⊕ Fin 2) (p : Point) := ⟪b i, v (pv p)⟫_K
  apply blocked (fun l => coeff (.inl l)) (coeff (.inr 0)) (coeff (.inr 1))
  · intro l p
    have be : b (.inl l) = u l := hb (.inl l) ⟨l,rfl⟩
    have hn : ‖v (lv l)‖ ≠ 0 := norm_ne_zero_iff.mpr (ln l)
    simpa [coeff, be, u, inner_smul_left, hn] using
      (faithful _ _ (lv_pv_ne l p)).trans (adj_lp l p)
  · intro p q hpq
    have hn : pv p ≠ pv q := fun he => hpq (Fin.ext (by
      have := congrArg Fin.val he
      change 12+p.val = 12+q.val at this
      omega))
    have hz : ⟪v (pv p), v (pv q)⟫_K = 0 := by
      by_contra hh
      exact adj_pp p q ((faithful _ _ hn).mp hh)
    have hs := (b.sum_inner_mul_inner (v (pv p)) (v (pv q))).trans hz
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two] at hs
    simpa only [coeff, ← starRingEnd_apply, inner_conj_symm, add_assoc] using hs

private theorem rank_lower_of_excluded {K : Type*} [RCLike K]
    (blocked : ExcludedCoordinates K) (M : Matrix Vertex Vertex K) (hM : M.PosSemidef)
    (hs : ∀ i j, i ≠ j → (M i j ≠ 0 ↔ Adjacent i j)) : 15 ≤ M.rank := by
  classical
  by_contra! small
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  let c (j : Vertex) : EuclideanSpace K Vertex := WithLp.toLp 2 (B.col j)
  let V := Submodule.span K (Set.range c)
  have hd : Module.finrank K V = M.rank := by
    have he : V = (Submodule.span K (Set.range B.col)).map
        (WithLp.linearEquiv 2 K (Vertex → K)).symm.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [he, LinearEquiv.finrank_map_eq, Matrix.finrank_span_range_col, hB,
        Matrix.star_eq_conjTranspose, Matrix.rank_conjTranspose_mul_self]
  let F := EuclideanSpace K (Fin (14 - M.rank))
  let E := WithLp 2 (V × F)
  have dim : Module.finrank K E = 14 := by
    rw [(WithLp.linearEquiv 2 K (V × F)).finrank_eq, Module.finrank_prod, hd]
    simp [F]
    omega
  let v (j : Vertex) : E := WithLp.toLp 2 (⟨c j, Submodule.subset_span ⟨j,rfl⟩⟩,0)
  apply no_fourteen blocked dim v
  intro i j hij
  have he : ⟪v i, v j⟫_K = M i j := by
    calc
      _ = (Bᴴ * B) i j := by
        rw [WithLp.prod_inner_apply]
        change ⟪c i, c j⟫_K + ⟪(0 : F), (0 : F)⟫_K = _
        rw [inner_zero_right, add_zero]
        exact inner_matrix_col_col B B i j
      _ = M i j := congrFun (congrFun hB.symm i) j
  rw [he]
  exact hs i j hij



end DeaettHallAG23

namespace DeaettHallAG23

open Matrix Polynomial
open scoped Matrix BigOperators ComplexConjugate

/-- A finite family of nonzero real coefficient triples has a common
evaluation point at which none of its quadratic polynomials vanishes. -/
private theorem separating_quadratics (a b c : Point → ℝ)
    (hn : ∀ i, a i = 0 → b i = 0 → c i = 0 → False) :
    ∃ t : ℝ, ∀ i, a i + b i*t + c i*t^2 ≠ 0 := by
  classical
  let P (i : Point) : Polynomial ℝ := C (a i) + C (b i) * X + C (c i) * X^2
  have nonzero (i : Point) : P i ≠ 0 := by
    intro h
    have h₀ := congrArg (Polynomial.eval 0) h
    have h₁ := congrArg (Polynomial.eval 1) h
    have h₂ := congrArg (Polynomial.eval (-1)) h
    simp [P] at h₀ h₁ h₂
    exact hn i h₀ (by linarith) (by linarith)
  have he : ∃ t : ℝ, (∏ i, P i).eval t ≠ 0 := by
    by_contra! h
    apply (Finset.prod_ne_zero_iff.mpr fun i _ => nonzero i : (∏ i, P i) ≠ 0)
    exact Polynomial.funext (by simpa using h)
  obtain ⟨t,ht⟩ := he
  rw [Polynomial.eval_prod] at ht
  use t
  intro i
  simpa [P] using (Finset.prod_ne_zero_iff.mp ht i (Finset.mem_univ i))

private theorem bloch_separate (x y : Point → ℂ) (hn : ∀ i, x i = 0 → y i = 0 → False) :
    ∃ t : ℝ, ∀ i, Complex.normSq (x i) - Complex.normSq (y i) +
      (x i * conj (y i)).re*t + (x i * conj (y i)).im*t^2 ≠ 0 := by
  apply separating_quadratics
  intro i hd hr hi
  have hz : x i * conj (y i) = 0 := Complex.ext (by simpa using hr) (by simpa using hi)
  rcases mul_eq_zero.mp hz with hx|hy
  · rw [hx, map_zero, zero_sub, neg_eq_zero] at hd
    exact hn i hx (Complex.normSq_eq_zero.mp hd)
  · have hy' : y i = 0 := by simpa using hy
    rw [hy', map_zero, sub_zero] at hd
    exact hn i (Complex.normSq_eq_zero.mp hd) hy'

/-- Three orthogonal nonzero columns in three complex dimensions resolve
the identity with reciprocal squared column lengths as weights. -/
private theorem frame_identity (R : Matrix (Fin 3) (Fin 3) ℂ)
    (h0 : ∀ i, R 0 i ≠ 0)
    (ho : ∀ i j, i ≠ j → ∑ k, conj (R k i) * R k j = 0) :
    ∃ w : Fin 3 → ℝ, (∀ i, 0 < w i) ∧ R * diagonal (fun i => (w i : ℂ)) * Rᴴ = 1 := by
  classical
  let d (i : Fin 3) := ∑ k, Complex.normSq (R k i)
  have pos (i) : 0 < d i := Finset.sum_pos' (fun k _ => Complex.normSq_nonneg _)
      ⟨0, Finset.mem_univ 0, Complex.normSq_pos.mpr (h0 i)⟩
  have hD : Rᴴ * R = diagonal (fun i => (d i : ℂ)) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [Matrix.mul_apply, d, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_sum]
    · simpa [Matrix.mul_apply, Matrix.diagonal_apply, h] using ho i j h
  refine ⟨fun i => (d i)⁻¹, fun i => inv_pos.mpr (pos i), ?_⟩
  let W : Matrix (Fin 3) (Fin 3) ℂ := diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ))
  have lhs : (W * Rᴴ) * R = 1 := by
    rw [Matrix.mul_assoc, hD]
    ext i j
    by_cases h : i = j
    · subst j
      simp [W, (pos i).ne']
    · simp [W, h]
  simpa only [Matrix.mul_assoc] using mul_eq_one_comm.mp lhs

end DeaettHallAG23

namespace DeaettHallAG23

open Matrix
open scoped Matrix ComplexConjugate BigOperators

private theorem complex_coordinates_impossible
    (A : Line → Point → ℂ) (x y : Point → ℂ)
    (hs : ∀ l p, A l p ≠ 0 ↔ incident l p)
    (ho : ∀ p q, p ≠ q → (∑ l, conj (A l p) * A l q) + conj (x p)*x q + conj (y p)*y q = 0) :
    False := by
  classical
  have pair (l) (i j : Fin 3) (hij : i ≠ j) :
      let p := triple l i
      let q := triple l j
      conj (A l p) * A l q + conj (x p)*x q + conj (y p)*y q = 0 := by
    dsimp only
    have hall := ho _ _ (triple_distinct l i j hij)
    have hs' : (∑ k, conj (A k (triple l i)) * A k (triple l j)) =
        conj (A l (triple l i)) * A l (triple l j) := by
      apply Finset.sum_eq_single l
      · intro k _ hk
        have hk' := unique_common_line l k i j hij hk
        by_cases hp : A k (triple l i) = 0
        · simp [hp]
        · have hq : A k (triple l j) = 0 := by
            by_contra hq
            exact hk' ⟨(hs k _).mp hp, (hs k _).mp hq⟩
          simp [hq]
      · simp
    simpa only [hs'] using hall
  have nz (p : Point) (hx : x p = 0) (hy : y p = 0) : False := by
    obtain ⟨l,i,rfl⟩ := (by decide : ∀ p : Point, ∃ l i, triple l i = p) p
    obtain ⟨j,hj⟩ := (by decide : ∀ i : Fin 3, ∃ j : Fin 3, i ≠ j) i
    have hh := pair l i j hj
    dsimp only at hh
    simp only [hx, hy, map_zero, zero_mul, add_zero, mul_eq_zero] at hh
    rcases hh with h|h
    · exact (hs _ _).mpr (triple_mem _ _) (by simpa using h)
    · exact (hs _ _).mpr (triple_mem _ _) h
  obtain ⟨t,ht⟩ := bloch_separate x y nz
  let f (i : Point) := Complex.normSq (x i) - Complex.normSq (y i) +
    (x i * conj (y i)).re*t + (x i * conj (y i)).im*t^2
  obtain ⟨l, h₁, h₂⟩ := monochromatic_line (fun p => decide (0 < f p))
  let R : Matrix (Fin 3) (Fin 3) ℂ := of ![fun i => A l (triple l i),
    fun i => x (triple l i), fun i => y (triple l i)]
  obtain ⟨w,hw,he⟩ := frame_identity R (fun i => (hs _ _).mpr (triple_mem _ _)) (by
    intro i j hij
    simpa [Fin.sum_univ_three, R, add_assoc] using pair l i j hij)
  have entry (i j : Fin 3) :
      (∑ k, (w k : ℂ) * (R i k * conj (R j k))) = if i=j then 1 else 0 := by
    have h := congrFun (congrFun he i) j
    rw [Matrix.mul_apply] at h
    simpa only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.one_apply,
      mul_assoc, mul_left_comm, mul_comm, starRingEnd_apply] using h
  have ax := congrArg Complex.re (entry 1 1)
  have ay := congrArg Complex.re (entry 2 2)
  have hr := congrArg Complex.re (entry 1 2)
  have hi := congrArg Complex.im (entry 1 2)
  have rr (a : ℝ) (z : ℂ) : ((a : ℂ)*z).re = a*z.re := by simp [Complex.mul_re]
  have ri (a : ℝ) (z : ℂ) : ((a : ℂ)*z).im = a*z.im := by simp [Complex.mul_im]
  simp [R, Complex.mul_conj, Complex.re_sum, rr] at ax ay
  have hr' : (∑ i, w i * (x (triple l i) * conj (y (triple l i))).re) = 0 := by
    simpa [R, Complex.re_sum, rr] using hr
  have hi' : (∑ i, w i * (x (triple l i) * conj (y (triple l i))).im) = 0 := by
    simpa [R, Complex.im_sum, ri] using hi
  have zero : (∑ i, w i * f (triple l i)) = 0 := by
    simp only [f, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← mul_assoc,
      ← Finset.sum_mul, ax, ay, hr', hi']
    ring
  simp only [decide_eq_decide] at h₁ h₂
  have signs (i : Fin 3) : 0 < f (triple l 0) ↔ 0 < f (triple l i) := by
    fin_cases i
    · rfl
    · exact h₁
    · exact h₁.trans h₂
  by_cases positive : 0 < f (triple l 0)
  · exact (Finset.sum_pos (fun i _ => mul_pos (hw i) ((signs i).mp positive))
      Finset.univ_nonempty).ne' zero
  · have negative (i : Fin 3) : f (triple l i) < 0 :=
      lt_of_le_of_ne (le_of_not_gt (mt (signs i).mpr positive)) (ht _)
    exact (Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (hw i) (negative i))
      Finset.univ_nonempty).ne zero

end DeaettHallAG23


namespace DeaettHallAG23

open Matrix
open scoped ComplexOrder MatrixOrder

open scoped InnerProductSpace

/-- The faithful representation in fifteen complex dimensions asked for in Question 5.3. -/
theorem question_5_3 : ∃ v : Vertex → EuclideanSpace ℂ Row,
    ∀ i j, i ≠ j → (⟪v i, v j⟫_ℂ ≠ 0 ↔ Adjacent i j) := by
  let B := castMatrix ℂ factor
  refine ⟨fun i => WithLp.toLp 2 (Bᵀ i), ?_⟩
  intro i j h
  rw [inner_matrix_col_col, ← alternate_gram_over]
  exact alternate_support_over i j h

#print axioms question_5_3

/-- Fifteen is the least rank of any faithful real PSD matrix for the incidence graph. -/
theorem real_minimum_psd_rank : IsLeast
    {r : ℕ | ∃ M : Matrix Vertex Vertex ℝ, M.PosSemidef ∧
      (∀ i j, i ≠ j → (M i j ≠ 0 ↔ Adjacent i j)) ∧ M.rank = r} 15 := by
  constructor
  · exact ⟨castMatrix ℝ labMatrix, lab_psd_over, lab_support_over, lab_rank_over⟩
  · rintro r ⟨M,hm,hs,rfl⟩
    exact rank_lower_of_excluded (fun A x y h g =>
      coordinates_impossible A x y h (by simpa using g)) M hm hs

/-- The same minimum holds among all faithful complex Hermitian PSD matrices. -/
theorem complex_minimum_psd_rank : IsLeast
    {r : ℕ | ∃ M : Matrix Vertex Vertex ℂ, M.PosSemidef ∧
      (∀ i j, i ≠ j → (M i j ≠ 0 ↔ Adjacent i j)) ∧ M.rank = r} 15 := by
  constructor
  · exact ⟨castMatrix ℂ labMatrix, lab_psd_over, lab_support_over, lab_rank_over⟩
  · rintro r ⟨M,hm,hs,rfl⟩
    exact rank_lower_of_excluded complex_coordinates_impossible M hm hs

#print axioms real_minimum_psd_rank
#print axioms complex_minimum_psd_rank

end DeaettHallAG23
