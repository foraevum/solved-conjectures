module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Logic.Function.Iterate
import Std.Data.TreeSet.Lemmas

public import Init.Data.Fin.Lemmas
public import Init.Data.List.FinRange
public import Init.Data.List.Nat.Sum
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.Nat.Coprime
import Lean.Elab.Tactic.Omega

@[expose] public section

set_option Elab.async false

/-! Six rational Beatty sets with common denominator 63.
The finite indicator tests whether the interval [xp/63,(x+1)p/63)
contains an integer. All phases and positions are residues modulo 63. -/

namespace FraenkelSixSet

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

abbrev Residue := Fin 63

/-- Least distance from xp to the next multiple of 63, compared with p. -/
def hit (p : Nat) (x : Residue) : Nat :=
  if (63 - (x.val * p) % 63) % 63 < p then 1 else 0

/-- A floor Beatty set on all integers has this periodic membership test. -/
theorem integer_beatty_iff (p x : Int) (hp : 0 < p) :
    (∃ n : Int, n * 63 / p = x) ↔ (-(x*p)) % 63 < p := by
  constructor
  · rintro ⟨n, hn⟩
    have hb := (Int.ediv_eq_iff_of_pos hp).1 hn
    omega
  · intro hd
    refine ⟨-((-(x*p)) / 63), (Int.ediv_eq_iff_of_pos hp).2 ?_⟩
    omega

#print axioms integer_beatty_iff

/-- The modular indicator agrees with the floor definition on a fundamental period. -/
theorem hit_iff_floor (p : Nat) (hp : 0 < p) (x : Residue) :
    hit p x = 1 ↔ ∃ n : Nat, n * 63 / p = x.val := by
  have hhit : hit p x = 1 ↔ (63 - (x.val * p) % 63) % 63 < p := by
    unfold hit
    split <;> simp_all
  rw [hhit]
  constructor
  · intro hd
    refine ⟨(x.val * p + 62) / 63, (Nat.div_eq_iff hp).2 ?_⟩
    omega
  · rintro ⟨n, hn⟩
    have hb := (Nat.div_eq_iff hp).1 hn
    omega

#print axioms hit_iff_floor

/-- Count the six sets, in descending order of their density numerators. -/
def count (s a b c d e x : Residue) : Nat :=
  hit 32 (x-s) + hit 16 (x-a) + hit 8 (x-b) +
    hit 4 (x-c) + hit 2 (x-d) + hit 1 (x-e)

theorem normalized_partition : ∀ x : Residue, count 31 30 28 24 16 0 x = 1 := by
  decide +kernel

#print axioms normalized_partition

private theorem sub_zero (x : Residue) : x - 0 = x := (by decide +kernel : ∀ t : Residue, t - 0 = t) x

private def firstWitness (r : Residue) : Residue :=
  [0,1,5,3,0,1,9,3,0,1,13,3,0,1,17,3,0,1,21,3,0,1,25,3,0,1,29,3,0,1,33,3,0,1,37,3,0,1,41,3,0,1,45,3,0,1,49,3,0,1,53,3,0,1,57,3,0,1,61,3,0,1,0].getD r.val 0

private theorem first_phase : ∀ r : Residue,
    (∀ x : Residue, hit 32 x + hit 16 (x-r) ≤ 1) → r = 62 := by
  have choices : ∀ r : Residue, r = 62 ∨
      1 < hit 32 (firstWitness r) + hit 16 ((firstWitness r)-r) := by decide +kernel
  intro r h
  rcases choices r with ok | bad
  · exact ok
  · have hx := h (firstWitness r)
    omega

private def secondWitness (r : Residue) : Residue :=
  [0,1,2,3,11,5,6,7,0,1,2,3,19,5,6,7,0,1,2,3,27,5,6,7,0,1,2,3,35,5,6,7,0,1,2,3,43,5,6,7,0,1,2,3,51,5,6,7,0,1,2,3,59,5,6,7,0,1,2,3,0,5,6].getD r.val 0

private theorem second_phase : ∀ r : Residue,
    (∀ x : Residue, hit 32 x + hit 16 (x-62) + hit 8 (x-r) ≤ 1) → r = 60 := by
  have choices : ∀ r : Residue, r = 60 ∨
      1 < hit 32 (secondWitness r) + hit 16 ((secondWitness r)-62) + hit 8 ((secondWitness r)-r) := by decide +kernel
  intro r h
  rcases choices r with ok | bad
  · exact ok
  · have hx := h (secondWitness r)
    omega

private def thirdWitness (r : Residue) : Residue :=
  [0,1,2,3,4,5,6,7,23,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7,39,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7,55,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7,0,9,10,11,12,13,14].getD r.val 0

private theorem third_phase : ∀ r : Residue,
    (∀ x : Residue, hit 32 x + hit 16 (x-62) + hit 8 (x-60) + hit 4 (x-r) ≤ 1) → r = 56 := by
  have choices : ∀ r : Residue, r = 56 ∨
      1 < hit 32 (thirdWitness r) + hit 16 ((thirdWitness r)-62) + hit 8 ((thirdWitness r)-60) + hit 4 ((thirdWitness r)-r) := by decide +kernel
  intro r h
  rcases choices r with ok | bad
  · exact ok
  · have hx := h (thirdWitness r)
    omega

private def fourthWitness (r : Residue) : Residue :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,47,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,0,17,18,19,20,21,22,23,24,25,26,27,28,29,30].getD r.val 0

private theorem fourth_phase : ∀ r : Residue,
    (∀ x : Residue, hit 32 x + hit 16 (x-62) + hit 8 (x-60) + hit 4 (x-56) + hit 2 (x-r) ≤ 1) → r = 48 := by
  have choices : ∀ r : Residue, r = 48 ∨
      1 < hit 32 (fourthWitness r) + hit 16 ((fourthWitness r)-62) + hit 8 ((fourthWitness r)-60) + hit 4 ((fourthWitness r)-56) + hit 2 ((fourthWitness r)-r) := by decide +kernel
  intro r h
  rcases choices r with ok | bad
  · exact ok
  · have hx := h (fourthWitness r)
    omega

private def lastWitness (r : Residue) : Residue :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62].getD r.val 0

private theorem last_phase : ∀ r : Residue,
    (∀ x : Residue, count 0 62 60 56 48 r x = 1) → r = 32 := by
  have choices : ∀ r : Residue, r = 32 ∨
      1 < hit 32 (lastWitness r) + hit 16 ((lastWitness r)-62) + hit 8 ((lastWitness r)-60) + hit 4 ((lastWitness r)-56) + hit 2 ((lastWitness r)-48) + hit 1 ((lastWitness r)-r) := by decide +kernel
  intro r h
  rcases choices r with ok | bad
  · exact ok
  · have hx := h (lastWitness r)
    simp only [count, sub_zero] at hx
    omega

private theorem anchored_unique (a b c d e : Residue)
    (h : ∀ x, count 0 a b c d e x = 1) :
    a = 62 ∧ b = 60 ∧ c = 56 ∧ d = 48 ∧ e = 32 := by
  have bound := h
  simp only [count, sub_zero] at bound
  obtain rfl := first_phase a (fun x => by have := bound x; omega)
  obtain rfl := second_phase b (fun x => by have := bound x; omega)
  obtain rfl := third_phase c (fun x => by have := bound x; omega)
  obtain rfl := fourth_phase d (fun x => by have := bound x; omega)
  exact ⟨rfl, rfl, rfl, rfl, last_phase _ h⟩

/-- For the binary support, fixing the singleton phase fixes every shift. -/
theorem normalized_unique (s a b c d : Residue)
    (h : ∀ x, count s a b c d 0 x = 1) :
    s = 31 ∧ a = 30 ∧ b = 28 ∧ c = 24 ∧ d = 16 := by
  have shift (x t : Residue) : x - (t-s) = (x+s)-t := by
    apply Fin.ext
    simp only [Fin.val_sub, Fin.val_add]
    have := x.isLt
    have := t.isLt
    have := s.isLt
    omega
  have cancel (x : Residue) : (x+s)-s = x := by
    have eq := shift x s
    have selfSub : s-s = 0 := (by decide +kernel : ∀ t : Residue, t-t = 0) _
    simpa only [selfSub, sub_zero] using eq.symm
  have hr := anchored_unique (a-s) (b-s) (c-s) (d-s) (0-s) (fun x => by
    simpa only [count, shift, sub_zero, cancel] using h (x+s))
  obtain ⟨ha,hb,hc,hd,he⟩ := hr
  have hs : s = 31 := (by decide +kernel : ∀ s : Residue, 0 - s = 32 → s = 31) s he
  subst s
  exact ⟨rfl, (by decide +kernel : ∀ a : Residue, a-31 = 62 → a = 30) _ ha,
    (by decide +kernel : ∀ b : Residue, b-31 = 60 → b = 28) _ hb,
    (by decide +kernel : ∀ c : Residue, c-31 = 56 → c = 24) _ hc,
    (by decide +kernel : ∀ d : Residue, d-31 = 48 → d = 16) _ hd⟩

#print axioms normalized_unique

/-- A unit modulo 63 has exponent dividing six, so its fifth power is its inverse. -/
theorem inverse_formula : ∀ u : Residue, u.val.Coprime 63 → u * u^5 = 1 := by decide +kernel

def binary : List Residue := [1,2,4,8,16,32]

def insertResidue (p : Residue) : List Residue → List Residue
  | [] => [p]
  | a::xs => if p.val ≤ a.val then p::a::xs else a::insertResidue p xs

def orbit (δ : Residue) : List Residue :=
  (binary.map (δ * ·)).foldr insertResidue []

def multiplicity (δ : Residue) : Nat := ((orbit δ).map Fin.val).sum / 63

def orbitCount (δ γ x : Residue) : Nat :=
  ((orbit δ).map (fun p => hit p.val ((x-γ) + (2*p)^5))).sum

private def orbitRows : List (List Residue) :=
  [[1,2,4,8,16,32],
   [5,10,17,20,34,40],
   [11,22,25,37,44,50],
   [13,19,26,38,41,52],
   [23,29,43,46,53,58],
   [31,47,55,59,61,62]]

private theorem row_cover (ps : List Residue) (y : Residue) (h : ps ∈ orbitRows) :
    (ps.map (fun p => hit p.val (y + (2*p)^5))).sum = (ps.map Fin.val).sum / 63 := by
  simp only [orbitRows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals revert y; decide +kernel

/-- Every unit scaling and every common translation gives a perfect cover. -/
theorem unit_orbit_cover (δ γ x : Residue) (h : δ.val.Coprime 63) :
    orbitCount δ γ x = multiplicity δ := by
  have classified : ∀ t : Residue, t.val.Coprime 63 → orbit t ∈ orbitRows := by
    decide +kernel
  exact row_cover _ (x-γ) (classified δ h)

#print axioms unit_orbit_cover

/-- Among scaled binary supports, the total zero-sum and proper subset
condition already force the denominator. Congruences may use the unreduced
numerators because subtracting multiples of q preserves divisibility. -/
theorem binary_modulus_unique (q δ : Nat) (hq : 3 ≤ q) (hu : q.Coprime δ)
    (total : q ∣ δ * 63)
    (minimal : ∀ l : List Nat, l.Sublist [1,2,4,8,16,32] →
      l ≠ [] → l.length < 6 → ¬ q ∣ δ * l.sum) : q = 63 := by
  have hd := hu.dvd_of_dvd_mul_left total
  have bound : q ≤ 63 := Nat.le_of_dvd (by decide) hd
  have divs : ∀ n : Fin 64, 3 ≤ n.val → n.val ∣ 63 →
      n.val = 3 ∨ n.val = 7 ∨ n.val = 9 ∨ n.val = 21 ∨ n.val = 63 := by decide +kernel
  rcases divs ⟨q, by omega⟩ hq hd with h|h|h|h|h
  · exact False.elim (minimal [1,2] (by decide) (by decide) (by decide)
      (by change q = 3 at h; rw [h]; exact Nat.dvd_mul_left 3 δ))
  · exact False.elim (minimal [1,2,4] (by decide) (by decide) (by decide)
      (by change q = 7 at h; rw [h]; exact Nat.dvd_mul_left 7 δ))
  · exact False.elim (minimal [1,8] (by decide) (by decide) (by decide)
      (by change q = 9 at h; rw [h]; exact Nat.dvd_mul_left 9 δ))
  · exact False.elim (minimal [1,4,16] (by decide) (by decide) (by decide)
      (by change q = 21 at h; rw [h]; exact Nat.dvd_mul_left 21 δ))
  · exact h

#print axioms binary_modulus_unique

/-- Bit x records membership of x in the unshifted period. -/
def floorMask (p : Nat) : Nat :=
  (List.range p).foldl (fun m n => m ||| (1 <<< (n * 63 / p))) 0

/-- The certified base rows are shared by all branches of the search. -/
def baseMask (p : Nat) : Nat :=
  (#[0,1,2147483649,4398048608257,
   140739635871745,1126037379354625,4507999823463425,18049651735527937,
   36170086419038337,72624976668147841,73201225751072833,146403289225889825,
   148763994174293025,297528130498216465,306844079503974929,307445587960205585,
   614891469123651721,615041662414243977,653624790013330569,658168288064905801,
   658811031761752649,1317624576693539401,1317625204986497317,1320199319393477925,
   1338295405152347301,1338876585995048101,1487676970734539413,1525124510031104661,
   1534220397519874645,1536477981234079061,1537227939801027925,1537228672809129301,
   3074457345618258603,3074460277650664107,3075208037193308843,3086490446775277227,
   3122873996730357163,3124009047692848491,3272809432432339803,3273392812299344731,
   3291486699033909979,3294060813440890587,3952873730080618203,3952874986665635255,
   3953517730362482103,3994373716748131255,3996644356013143927,3996794549303736183,
   4304242629491486447,4313866764791176943,4314157887929171439,4462924223277399007,
   4465282729201498079,4538484792676315071,4575373530093313983,4575515932008349567,
   4602661192559623935,4607180217628228607,4610559981048033279,4611545278791516159,
   4611683819403083775,4611686016279904255,4611686018427387903] : Array Nat)[p]?.getD 0

theorem baseMask_floor : ∀ p : Residue, baseMask p.val = floorMask p.val := by decide +kernel

#print axioms baseMask_floor

/-- Rotate a 63-bit occupancy mask by r places. -/
def rotated (m r : Nat) : Nat :=
  ((m <<< r) ||| (m >>> (63-r))) % 2^63

def translates (p : Nat) : List Nat :=
  (List.range (63 / p.gcd 63)).map (rotated (baseMask p))

/-- Reducing a shift to the intrinsic period loses no translated rows. -/
theorem translated_mask_mem (p r : Residue) :
    rotated (baseMask p.val) r.val ∈ translates p.val := by
  have period : 0 < 63 / p.val.gcd 63 :=
    (by decide +kernel : ∀ t : Residue, 0 < 63 / t.val.gcd 63) p
  have same : ∀ p r : Residue, rotated (baseMask p.val) (r.val % (63 / p.val.gcd 63)) =
      rotated (baseMask p.val) r.val := by decide +kernel
  exact List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ period), same _ _⟩

/-- Data are in decreasing density order. Each bit row is the occupancy
of a translate, and its intersection with the earlier rows is empty. -/
def Fits : Nat → Nat → List (Nat × Nat) → Prop
  | _, _, [] => True
  | upper, used, (p,m)::xs =>
    0 < p ∧ p < upper ∧ (∀ a ∈ xs, a.1 ≤ p) ∧
    m ∈ translates p ∧ m &&& used = 0 ∧ Fits p (m ||| used) xs

private def numbers (xs : List (Nat × Nat)) := xs.map Prod.fst

private theorem sum_bound (xs : List (Nat × Nat)) (p : Nat)
    (h : ∀ a ∈ xs, a.1 ≤ p) : (numbers xs).sum ≤ xs.length * p := by
  induction xs with
  | nil => simp [numbers]
  | cons a xs ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun x hx => h x (by simp [hx]))
    simp only [numbers, List.map_cons, List.sum_cons, List.length_cons,
      Nat.succ_mul] at *
    omega

/-- Enumerate the possible numerators for the remaining disjoint rows. -/
private def search : Nat → Nat → Nat → Nat → List (List Nat)
  | 0, rest, _, _ => if rest = 0 then [[]] else []
  | n+1, rest, upper, used =>
    ((List.range upper).filter (fun p => decide (0 < p ∧ p ≤ rest ∧ rest ≤ (n+1)*p))).flatMap
      (fun p => ((translates p).filter (fun m => m &&& used == 0)).flatMap
        (fun m => (search n (rest-p) p (m ||| used)).map (p :: ·)))

private theorem search_complete (xs : List (Nat × Nat)) (upper used : Nat)
    (h : Fits upper used xs) :
    numbers xs ∈ search xs.length (numbers xs).sum upper used := by
  induction xs generalizing upper used with
  | nil => simp [numbers, search]
  | cons a xs ih =>
    obtain ⟨p,m⟩ := a
    obtain ⟨hp,hlt,hbound,hm,hd,ht⟩ := h
    have hs := sum_bound _ _ hbound
    have hsize : p + (numbers xs).sum ≤ (xs.length+1)*p := by
      rw [Nat.succ_mul]; omega
    change p :: numbers xs ∈ search (xs.length+1) (p+(numbers xs).sum) upper used
    simp only [search]
    apply List.mem_flatMap.mpr
    refine ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, by simp [hp,hsize]⟩, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨m, List.mem_filter.mpr ⟨hm, by simp [hd]⟩, ?_⟩
    apply List.mem_map.mpr
    exact ⟨_, by simpa using ih p (m ||| used) ht, rfl⟩

private def rootSupports (p : Nat) : List (List Nat) :=
  (search 5 (63-p) p (baseMask p)).map (p :: ·)

private def expected (p : Nat) : List (List Nat) :=
  if p = 32 then [[32,16,8,4,2,1]] else []

-- Separate bounded checks keep kernel reduction memory local to each block.
private theorem block0 : ∀ i : Fin 3, rootSupports (0*3+i.val) = expected (0*3+i.val) := by
  decide +kernel
private theorem block1 : ∀ i : Fin 3, rootSupports (1*3+i.val) = expected (1*3+i.val) := by
  decide +kernel
private theorem block2 : ∀ i : Fin 3, rootSupports (2*3+i.val) = expected (2*3+i.val) := by
  decide +kernel
private theorem block3 : ∀ i : Fin 3, rootSupports (3*3+i.val) = expected (3*3+i.val) := by
  decide +kernel
private theorem block4 : ∀ i : Fin 3, rootSupports (4*3+i.val) = expected (4*3+i.val) := by
  decide +kernel
private theorem block5 : ∀ i : Fin 3, rootSupports (5*3+i.val) = expected (5*3+i.val) := by
  decide +kernel
private theorem block6 : ∀ i : Fin 3, rootSupports (6*3+i.val) = expected (6*3+i.val) := by
  decide +kernel
private theorem block7 : ∀ i : Fin 3, rootSupports (7*3+i.val) = expected (7*3+i.val) := by
  decide +kernel
private theorem block8 : ∀ i : Fin 3, rootSupports (8*3+i.val) = expected (8*3+i.val) := by
  decide +kernel
private theorem block9 : ∀ i : Fin 3, rootSupports (9*3+i.val) = expected (9*3+i.val) := by
  decide +kernel
private theorem block10 : ∀ i : Fin 3, rootSupports (10*3+i.val) = expected (10*3+i.val) := by
  decide +kernel
private theorem block11 : ∀ i : Fin 3, rootSupports (11*3+i.val) = expected (11*3+i.val) := by
  decide +kernel
private theorem block12 : ∀ i : Fin 3, rootSupports (12*3+i.val) = expected (12*3+i.val) := by
  decide +kernel
private theorem block13 : ∀ i : Fin 3, rootSupports (13*3+i.val) = expected (13*3+i.val) := by
  decide +kernel
private theorem block14 : ∀ i : Fin 3, rootSupports (14*3+i.val) = expected (14*3+i.val) := by
  decide +kernel
private theorem block15 : ∀ i : Fin 3, rootSupports (15*3+i.val) = expected (15*3+i.val) := by
  decide +kernel
private theorem block16 : ∀ i : Fin 3, rootSupports (16*3+i.val) = expected (16*3+i.val) := by
  decide +kernel
private theorem block17 : ∀ i : Fin 3, rootSupports (17*3+i.val) = expected (17*3+i.val) := by
  decide +kernel
private theorem block18 : ∀ i : Fin 3, rootSupports (18*3+i.val) = expected (18*3+i.val) := by
  decide +kernel
private theorem block19 : ∀ i : Fin 3, rootSupports (19*3+i.val) = expected (19*3+i.val) := by
  decide +kernel
private theorem block20 : ∀ i : Fin 3, rootSupports (20*3+i.val) = expected (20*3+i.val) := by
  decide +kernel

private theorem root_checked (p : Residue) : rootSupports p.val = expected p.val := by
  let i : Fin 3 := ⟨p.val % 3, Nat.mod_lt _ (by decide)⟩
  have hi : p.val = (p.val/3)*3 + i.val := by dsimp [i]; omega
  have hb : p.val/3 = 0 ∨ p.val/3 = 1 ∨ p.val/3 = 2 ∨ p.val/3 = 3 ∨ p.val/3 = 4 ∨ p.val/3 = 5 ∨ p.val/3 = 6 ∨ p.val/3 = 7 ∨ p.val/3 = 8 ∨ p.val/3 = 9 ∨ p.val/3 = 10 ∨ p.val/3 = 11 ∨ p.val/3 = 12 ∨ p.val/3 = 13 ∨ p.val/3 = 14 ∨ p.val/3 = 15 ∨ p.val/3 = 16 ∨ p.val/3 = 17 ∨ p.val/3 = 18 ∨ p.val/3 = 19 ∨ p.val/3 = 20 := by have := p.isLt; omega
  rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [hi,h]
  · exact block0 i
  · exact block1 i
  · exact block2 i
  · exact block3 i
  · exact block4 i
  · exact block5 i
  · exact block6 i
  · exact block7 i
  · exact block8 i
  · exact block9 i
  · exact block10 i
  · exact block11 i
  · exact block12 i
  · exact block13 i
  · exact block14 i
  · exact block15 i
  · exact block16 i
  · exact block17 i
  · exact block18 i
  · exact block19 i
  · exact block20 i

/-- Any six disjoint rational Beatty translates of total density one in
period 63 have binary numerators. Positions are measured from the phase
of the largest set, whose row is therefore the unshifted base mask. -/
theorem period63_support_unique (p : Residue) (xs : List (Nat × Nat))
    (hlen : xs.length = 5) (total : p.val + (xs.map Prod.fst).sum = 63)
    (fits : Fits p.val (baseMask p.val) xs) :
    p.val :: xs.map Prod.fst = [32,16,8,4,2,1] := by
  have mem := search_complete _ _ _ fits
  have rest : (numbers xs).sum = 63 - p.val := by
    change p.val + (numbers xs).sum = 63 at total
    omega
  rw [hlen,rest] at mem
  have headmem : p.val :: numbers xs ∈ rootSupports p.val := List.mem_map_of_mem mem
  rw [root_checked p, expected] at headmem
  split at headmem
  · simpa [numbers] using headmem
  · simp at headmem

#print axioms translated_mask_mem
#print axioms period63_support_unique

/-- The covering multiplicity at a residue for six rows in decreasing numerator order. -/
def sixCount (p r : Fin 6 → Residue) (x : Residue) : Nat :=
  hit (p 0).val (x-r 0) + hit (p 1).val (x-r 1) + hit (p 2).val (x-r 2) +
    hit (p 3).val (x-r 3) + hit (p 4).val (x-r 4) + hit (p 5).val (x-r 5)

private def sumAt (xs : List Residue) (f : Residue → Nat) : Nat := (xs.map f).sum

private theorem sumAt_add (xs : List Residue) (f g : Residue → Nat) :
    sumAt xs (fun x => f x + g x) = sumAt xs f + sumAt xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumAt, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem sumAt_one (xs : List Residue) : sumAt xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumAt, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem row_mass (p r : Residue) :
    sumAt (List.finRange 63) (fun x => hit p.val (x-r)) = p.val := by
  let xs := List.finRange 63
  have cycle : ∀ r : Residue, xs.map (fun x => x-r) = xs.drop (63-r.val) ++ xs.take (63-r.val) := by
    dsimp [xs]
    decide +kernel
  have base : ∀ p : Residue, ((List.finRange 63).map (hit p.val)).sum = p.val := by decide +kernel
  change ((xs.map (fun x => hit p.val (x-r)))).sum = p.val
  change (xs.map ((hit p.val) ∘ (fun x => x-r))).sum = p.val
  rw [← List.map_map, cycle, List.map_append, List.sum_append_nat, Nat.add_comm,
    ← List.sum_append_nat, ← List.map_append, List.take_append_drop]
  exact base p

private def mask (p r : Residue) := rotated (baseMask p.val) r.val

private theorem mask_bit (p r x : Residue) : ((mask p r).testBit x.val).toNat = hit p.val (x-r) := by
  have base : ∀ p x : Residue, ((baseMask p.val).testBit x.val).toNat = hit p.val x := by decide +kernel
  have size : baseMask p.val < 2^63 := (by decide +kernel : ∀ p : Residue, baseMask p.val < 2^63) p
  simp only [mask, rotated, Nat.testBit_mod_two_pow, x.isLt, decide_true, Bool.true_and,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have hr := r.isLt
  have hx := x.isLt
  by_cases h : r.val ≤ x.val
  · have high : (baseMask p.val).testBit (63-r.val+x.val) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le size (Nat.pow_le_pow_right (by decide) (by omega)))
    have idx : (x-r).val = x.val-r.val := by simp only [Fin.val_sub]; omega
    simpa only [h, decide_true, Bool.true_and, high, Bool.or_false, ← idx] using base p (x-r)
  · have idx : (x-r).val = 63-r.val+x.val := by simp only [Fin.val_sub]; omega
    simpa only [h, decide_false, Bool.false_and, Bool.false_or, ← idx] using base p (x-r)

private theorem exclusive_bits : ∀ a b c d e f : Bool,
    a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat ≤ 1 →
    (b && a) = false ∧ (c && (b || a)) = false ∧ (d && (c || (b || a))) = false ∧
    (e && (d || (c || (b || a)))) = false ∧ (f && (e || (d || (c || (b || a))))) = false := by
  decide +kernel

private theorem disjoint_masks (w : Fin 6 → Nat) (h : ∀ x : Nat,
    ((w 0).testBit x).toNat + ((w 1).testBit x).toNat + ((w 2).testBit x).toNat +
    ((w 3).testBit x).toNat + ((w 4).testBit x).toNat + ((w 5).testBit x).toNat ≤ 1) :
    (w 1 &&& w 0) = 0 ∧ (w 2 &&& (w 1 ||| w 0)) = 0 ∧
    (w 3 &&& (w 2 ||| (w 1 ||| w 0))) = 0 ∧
    (w 4 &&& (w 3 ||| (w 2 ||| (w 1 ||| w 0)))) = 0 ∧
    (w 5 &&& (w 4 ||| (w 3 ||| (w 2 ||| (w 1 ||| w 0))))) = 0 := by
  have b (x : Nat) := exclusive_bits _ _ _ _ _ _ (h x)
  refine ⟨Nat.eq_of_testBit_eq fun x => ?_, Nat.eq_of_testBit_eq fun x => ?_,
    Nat.eq_of_testBit_eq fun x => ?_, Nat.eq_of_testBit_eq fun x => ?_, Nat.eq_of_testBit_eq fun x => ?_⟩
  all_goals simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  · exact (b x).1
  · exact (b x).2.1
  · exact (b x).2.2.1
  · exact (b x).2.2.2.1
  · exact (b x).2.2.2.2

/-- A partition stated directly by its six floor indicators has exactly the
binary numerators and the canonical relative shifts. The hypotheses simply
order the six positive numerators and assert constant multiplicity one. -/
theorem period63_disjoint_cover (p r : Fin 6 → Residue) (hp : 0 < (p 5).val)
    (descending : ∀ i j : Fin 6, i < j → (p j).val < (p i).val)
    (cover : ∀ x, sixCount p r x = 1) :
    [(p 0).val,(p 1).val,(p 2).val,(p 3).val,(p 4).val,(p 5).val] = [32,16,8,4,2,1] ∧
    r 1-r 0 = 62 ∧ r 2-r 0 = 60 ∧ r 3-r 0 = 56 ∧ r 4-r 0 = 48 ∧ r 5-r 0 = 32 := by
  let t (i : Fin 6) := r i - r 0
  let w (i : Fin 6) := mask (p i) (t i)
  have t0 : t 0 = 0 := (by decide +kernel : ∀ a : Residue, a-a = 0) (r 0)
  have anchor (x : Residue) : sixCount p t x = 1 := by
    have shift (x a b : Residue) : x-(a-b) = (x+b)-a := by
      apply Fin.ext
      simp only [Fin.val_sub, Fin.val_add]
      have := x.isLt
      have := a.isLt
      have := b.isLt
      omega
    simpa only [sixCount, t, shift] using cover (x+r 0)
  have total := congrArg (sumAt (List.finRange 63)) (funext anchor)
  change sumAt (List.finRange 63) (fun x =>
    hit (p 0).val (x-t 0) + hit (p 1).val (x-t 1) + hit (p 2).val (x-t 2) +
    hit (p 3).val (x-t 3) + hit (p 4).val (x-t 4) + hit (p 5).val (x-t 5)) =
    sumAt (List.finRange 63) (fun _ => 1) at total
  simp only [sumAt_add, row_mass, sumAt_one, List.length_finRange] at total
  have bits (x : Nat) : ((w 0).testBit x).toNat + ((w 1).testBit x).toNat + ((w 2).testBit x).toNat +
      ((w 3).testBit x).toNat + ((w 4).testBit x).toNat + ((w 5).testBit x).toNat ≤ 1 := by
    by_cases hx : x < 63
    · have bit (i : Fin 6) : ((w i).testBit x).toNat = hit (p i).val (⟨x,hx⟩-t i) :=
        mask_bit (p i) (t i) ⟨x,hx⟩
      simp only [bit]
      exact Nat.le_of_eq (anchor ⟨x,hx⟩)
    · have high (i : Fin 6) : (w i).testBit x = false := by
        simp only [w, mask, rotated, Nat.testBit_mod_two_pow, hx, decide_false, Bool.false_and]
      simp [high]
  obtain ⟨b1,b2,b3,b4,b5⟩ := disjoint_masks w bits
  have first : w 0 = baseMask (p 0).val := by
    simp only [w, t0]
    exact (by decide +kernel : ∀ a : Residue, mask a 0 = baseMask a.val) (p 0)
  have m (i : Fin 6) : w i ∈ translates (p i).val := translated_mask_mem _ _
  have d1 := descending 0 1 (by decide)
  have d2 := descending 1 2 (by decide)
  have d3 := descending 2 3 (by decide)
  have d4 := descending 3 4 (by decide)
  have d5 := descending 4 5 (by decide)
  let rows := [((p 1).val,w 1), ((p 2).val,w 2), ((p 3).val,w 3), ((p 4).val,w 4), ((p 5).val,w 5)]
  have fits : Fits (p 0).val (baseMask (p 0).val) rows := by
    rw [← first]
    simp [rows, Fits, m, b1, b2, b3, b4, b5]
    omega
  have support := period63_support_unique (p 0) rows (by rfl) (by simp [rows]; omega) fits
  change [(p 0).val,(p 1).val,(p 2).val,(p 3).val,(p 4).val,(p 5).val] = [32,16,8,4,2,1] at support
  refine ⟨support, ?_⟩
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ : (p 0).val=32 ∧ (p 1).val=16 ∧ (p 2).val=8 ∧
      (p 3).val=4 ∧ (p 4).val=2 ∧ (p 5).val=1 := by simpa using support
  apply anchored_unique (t 1) (t 2) (t 3) (t 4) (t 5)
  intro x
  simpa only [sixCount, count, h0, h1, h2, h3, h4, h5, t0] using anchor x

#print axioms period63_disjoint_cover

end FraenkelSixSet

namespace FraenkelSixSet.General

open Finset
open scoped BigOperators

abbrev I := Fin 6

def magnitude (q a : ℕ) := min (a % q) (q - a % q)

def saw (q p : ℕ) (r x : ZMod q) : ℕ := (-(p : ZMod q) * (x-r)).val

def indicator (q p : ℕ) (r x : ZMod q) : ℕ := if saw q p r x < p then 1 else 0

def Covered (q : ℕ) (p : I → ℕ) (r : I → ZMod q) : Prop :=
  ∃ c : ℕ, ∀ x, ∑ i, indicator q (p i) (r i) x = c

def PotentialConstant (q : ℕ) (p : I → ℕ) (r : I → ZMod q) : Prop :=
  ∀ x : ZMod q, (∑ i, (saw q (p i) (r i) x : ℤ)) = ∑ i, (saw q (p i) (r i) 0 : ℤ)

structure Admissible (q : ℕ) (p : I → ℕ) : Prop where
  period : 3 ≤ q
  bounds : ∀ i, 0 < p i ∧ p i < q
  distinct : Function.Injective p
  primitive : Finset.univ.gcd (fun i => (p i).gcd q) = 1
  proper : ∀ s : Finset I, s.Nonempty → s ≠ Finset.univ → ¬ q ∣ ∑ i ∈ s, p i

/-- A generalized inverse of b modulo q, and the unsigned distance of a times that inverse. -/
def distance (q a b : ℕ) := magnitude q (a * ((b : ZMod q)⁻¹).val)

noncomputable def sineEntry (q a b : ℕ) : ℝ :=
  if b.gcd q ∣ a then
    ((b.gcd q : ℕ) : ℝ) / ((a.gcd q : ℕ) : ℝ) *
      Real.sin (Real.pi * ((a.gcd q : ℕ) : ℝ) / (q : ℝ)) /
      Real.sin (Real.pi * (distance q a b : ℝ) / (q : ℝ))
  else 0

/-- This is the necessary inequality at the frequency given by each unsigned numerator. -/
def SineRows (q : ℕ) (p : I → ℕ) : Prop := ∀ k : I,
  1 ≤ ∑ i, if i = k then 0 else sineEntry q (magnitude q (p k)) (magnitude q (p i))

def scale : ℕ := 2^24

def gridEntry (q a b : ℕ) : ℕ :=
  let d := distance q a b
  let den := d * (6*q*q-10*d*d)
  if b.gcd q ∣ a then (scale * b.gcd q * 6*q*q + den - 1) / den else 0

def GridRows (q : ℕ) (p : I → ℕ) : Prop := ∀ k : I,
  scale ≤ ∑ i, if i = k then 0 else gridEntry q (magnitude q (p k)) (magnitude q (p i))

def Neighbor (q a b : ℕ) : Prop := ∃ h : ℕ, (h = 2 ∨ h = 3) ∧ h.Coprime q ∧
  (magnitude q (h*a) = b ∨ magnitude q (h*b) = a)

inductive Grows (q : ℕ) : List ℕ → Prop where
  | root : Grows q [1]
  | step {s x} : Grows q s → x ∉ s → (∃ y ∈ s, Neighbor q x y) → Grows q (x :: s)

def CycleModulus (q : ℕ) : Prop := ∃ a b : ℕ, 1 ≤ a+b ∧ a+b ≤ 6 ∧
  (q ∣ 2^a*3^b-1 ∨ q ∣ 2^a*3^b+1)

def RangeAndGrowth (q : ℕ) (p : I → ℕ) : Prop :=
  q ≤ 33 ∨ (q ≤ 730 ∧ CycleModulus q ∧
    ∃ s, Grows q s ∧ s.Perm (List.ofFn (fun i => magnitude q (p i))))

end FraenkelSixSet.General

namespace FraenkelSixSet.General

open Finset
open scoped BigOperators

private def potential (q : ℕ) (p : I → ℕ) (r : I → ZMod q) (x : ZMod q) : ℤ :=
  ∑ i, (saw q (p i) (r i) x : ℤ)

private theorem saw_step {q p : ℕ} [NeZero q] (hp : p < q) (r x : ZMod q) :
    (saw q p r (x+1) : ℤ) - (saw q p r x : ℤ) =
      (q : ℤ) * (indicator q p r x : ℤ) - (p : ℤ) := by
  let a : ZMod q := -(p : ZMod q) * (x-r)
  have e : -(p : ZMod q) * (x+1-r) = a-p := by dsimp [a]; ring
  have v := ZMod.val_natCast_of_lt hp
  change ((-(p : ZMod q) * (x+1-r)).val : ℤ) - (a.val : ℤ) =
    (q : ℤ) * ((if a.val < p then 1 else 0 : ℕ) : ℤ) - p
  rw [e]
  by_cases h : a.val < p
  · have pn : (p : ZMod q) ≠ 0 := by
      intro he
      have hp0 := congrArg ZMod.val he
      simp only [v, ZMod.val_zero] at hp0
      omega
    have nv : (-(p : ZMod q)).val = q-p := by simp only [ZMod.neg_val, pn, ite_false, v]
    have small : a.val + (-(p : ZMod q)).val < q := by rw [nv]; omega
    rw [sub_eq_add_neg a (p : ZMod q), ZMod.val_add_of_lt small, nv, ite_eq_left h]
    push_cast
    omega
  · have le : (p : ZMod q).val ≤ a.val := by rw [v]; omega
    rw [ZMod.val_sub le, v, ite_eq_right h]
    push_cast
    omega

private theorem potential_step {q : ℕ} [NeZero q] {p : I → ℕ} (bounds : ∀ i, p i < q)
    (r : I → ZMod q) (x : ZMod q) :
    potential q p r (x+1) - potential q p r x =
      (q : ℤ) * (∑ i, indicator q (p i) (r i) x : ℕ) - (∑ i, p i : ℕ) := by
  unfold potential
  push_cast
  rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => saw_step (bounds i) (r i) x

private theorem potential_telescopes {q : ℕ} [NeZero q] {p : I → ℕ} (bounds : ∀ i, p i < q)
    {r : I → ZMod q} {c : ℕ} (hc : ∀ x, ∑ i, indicator q (p i) (r i) x = c) (n : ℕ) :
    potential q p r (n : ZMod q) = potential q p r 0 +
      (n : ℤ) * ((q : ℤ)*c - (∑ i, p i : ℕ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := potential_step bounds r (n : ZMod q)
    rw [hc] at step
    simp only [Nat.cast_succ, add_mul, one_mul]
    omega

theorem covered_mass {q c : ℕ} {p : I → ℕ} {r : I → ZMod q} (ha : Admissible q p)
    (hc : ∀ x, ∑ i, indicator q (p i) (r i) x = c) : q*c = ∑ i, p i := by
  let _ : NeZero q := ⟨by have := ha.period; omega⟩
  have ht := potential_telescopes (fun i => (ha.bounds i).2) hc q
  rw [ZMod.natCast_self] at ht
  have zero : (q : ℤ) * ((q : ℤ)*c - (∑ i, p i : ℕ)) = 0 := by omega
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have eqn := (mul_eq_zero.mp zero).resolve_left hq
  exact_mod_cast (sub_eq_zero.mp eqn)

theorem covered_potential {q : ℕ} {p : I → ℕ} {r : I → ZMod q} (ha : Admissible q p)
    (hc : Covered q p r) : PotentialConstant q p r := by
  let _ : NeZero q := ⟨by have := ha.period; omega⟩
  obtain ⟨c, hc⟩ := hc
  have mass : (q : ℤ) * c = (∑ i, p i : ℕ) := by exact_mod_cast covered_mass ha hc
  intro x
  have ht := potential_telescopes (fun i => (ha.bounds i).2) hc x.val
  simpa only [ZMod.natCast_zmod_val, mass, sub_self, mul_zero, add_zero, potential] using ht

private theorem potential_covered {q : ℕ} {p : I → ℕ} {r : I → ZMod q} (ha : Admissible q p)
    (hp : PotentialConstant q p r) : Covered q p r := by
  let _ : NeZero q := ⟨by have := ha.period; omega⟩
  refine ⟨∑ i, indicator q (p i) (r i) 0, fun x => ?_⟩
  have step (y : ZMod q) : (q : ℤ) * (∑ i, indicator q (p i) (r i) y : ℕ) = (∑ i, p i : ℕ) := by
    have h := potential_step (fun i => (ha.bounds i).2) r y
    have a : potential q p r (y+1) = potential q p r 0 := hp _
    have b : potential q p r y = potential q p r 0 := hp _
    rw [a,b,sub_self] at h
    omega
  have h := (step x).trans (step 0).symm
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  exact_mod_cast mul_left_cancel₀ hq h

/-- Applying a unit to all numerators and its inverse to the shifts permutes
positions in the sum of the least-residue potentials. -/
def scaledP {q : ℕ} (s : (ZMod q)ˣ) (p : I → ℕ) (i : I) : ℕ := (s * (p i : ZMod q)).val

def scaledR {q : ℕ} (s : (ZMod q)ˣ) (r : I → ZMod q) (i : I) : ZMod q := ↑s⁻¹ * r i

private theorem scale_potential {q : ℕ} [NeZero q] (s : (ZMod q)ˣ) (p : I → ℕ)
    (r : I → ZMod q) (x : ZMod q) :
    potential q (scaledP s p) (scaledR s r) x = potential q p r ((s : ZMod q)*x) := by
  apply sum_congr rfl
  intro i _
  simp only [saw, scaledP, scaledR, ZMod.natCast_zmod_val]
  apply congrArg (fun a : ZMod q => (a.val : ℤ))
  have e : ((s : ZMod q) * (↑s⁻¹ : ZMod q))=1 := by simp
  linear_combination (p i : ZMod q) * r i * e

private theorem scale_admissible {q : ℕ} [NeZero q] {p : I → ℕ} (ha : Admissible q p)
    (s : (ZMod q)ˣ) (k : I) (one : scaledP s p k = 1) : Admissible q (scaledP s p) := by
  refine ⟨ha.period, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ZMod.val_lt _⟩
    apply ZMod.val_pos.mpr
    intro hz
    have he : (s : ZMod q) * (p i : ZMod q) = (s : ZMod q)*0 := by simpa using hz
    have pz := s.isUnit.mul_left_cancel he
    have hv := congrArg ZMod.val pz
    rw [ZMod.val_natCast_of_lt (ha.bounds i).2, ZMod.val_zero] at hv
    exact (ha.bounds i).1.ne' hv
  · intro i j eqn
    have e : (s : ZMod q)*(p i : ZMod q) = (s : ZMod q)*(p j : ZMod q) := ZMod.val_injective q eqn
    have hv := congrArg ZMod.val (s.isUnit.mul_left_cancel e)
    rw [ZMod.val_natCast_of_lt (ha.bounds i).2, ZMod.val_natCast_of_lt (ha.bounds j).2] at hv
    exact ha.distinct hv
  · apply Nat.dvd_one.mp
    have hh : (Finset.univ.gcd (fun i => (scaledP s p i).gcd q)) ∣ (scaledP s p k).gcd q :=
      Finset.gcd_dvd (Finset.mem_univ k)
    simpa [one] using hh
  · intro S hS hN bad
    apply ha.proper S hS hN
    rw [← ZMod.natCast_eq_zero_iff]
    have eqn := (ZMod.natCast_eq_zero_iff _ _).mpr bad
    push_cast at eqn ⊢
    simp only [scaledP, ZMod.natCast_zmod_val, ← Finset.mul_sum] at eqn
    exact s.isUnit.mul_left_cancel (by simpa using eqn)

/-- Membership of the actual floor Beatty sequence at an arbitrary integer. -/
theorem integer_floor_indicator {q p : ℕ} (hp : 0 < p) (hpq : p < q) (r x : ℤ) :
    (∃ n : ℤ, n*(q : ℤ)/(p : ℤ)+r=x) ↔ indicator q p (r : ZMod q) (x : ZMod q) = 1 := by
  let _ : NeZero q := ⟨by omega⟩
  let y := x-r
  let a := y*(p : ℤ)
  have ppos : 0 < (p : ℤ) := by exact_mod_cast hp
  have qpos : 0 < (q : ℤ) := by omega
  have castneg : ((-a : ℤ) : ZMod q) = -(p : ZMod q)*((x : ZMod q)-(r : ZMod q)) := by
    dsimp [a,y]; push_cast; ring
  have residue : (saw q p (r : ZMod q) (x : ZMod q) : ℤ) = (-a) % q := by
    unfold saw
    rw [← castneg, ZMod.val_intCast]
  have hiff : indicator q p (r : ZMod q) (x : ZMod q) = 1 ↔ (-a) % q < p := by
    unfold indicator
    split <;> omega
  rw [hiff]
  constructor
  · rintro ⟨n,hn⟩
    have eqn : n*(q : ℤ)/(p : ℤ) = y := by dsimp [y]; omega
    have bounds := (Int.ediv_eq_iff_of_pos ppos).mp eqn
    have lo : 0 ≤ -a+n*q := by dsimp [a]; nlinarith only [bounds.1]
    have hi : -a+n*q < p := by dsimp [a]; nlinarith only [bounds.2]
    have id := Int.emod_eq_of_lt lo (show -a+n*q < q by omega)
    rw [Int.add_mul_emod_self_right] at id
    omega
  · intro h
    have nonneg := Int.emod_nonneg (-a) qpos.ne'
    have identity := Int.emod_add_ediv_mul (-a) (q : ℤ)
    refine ⟨-((-a)/(q : ℤ)), ?_⟩
    have eqn : -((-a)/(q : ℤ))*(q : ℤ)/(p : ℤ) = y := by
      apply (Int.ediv_eq_iff_of_pos ppos).mpr
      dsimp [a] at identity h nonneg ⊢
      constructor <;> nlinarith only [identity,h,nonneg]
    dsimp [y] at eqn
    omega

/-- Every integer lies in the same number of the six shifted floor sequences. -/
noncomputable def IntegerCover (q : ℕ) (p : I → ℕ) (r : I → ℤ) : Prop := by
  classical
  exact ∃ c : ℕ, ∀ x : ℤ, (∑ i, if ∃ n : ℤ, n*(q : ℤ)/(p i : ℤ)+r i=x then 1 else 0) = c

theorem integerCover_iff {q : ℕ} {p : I → ℕ} (r : I → ℤ) (ha : Admissible q p) :
    IntegerCover q p r ↔ Covered q p (fun i => (r i : ZMod q)) := by
  classical
  let _ : NeZero q := ⟨by have := ha.period; omega⟩
  have eqn (x : ℤ) : (∑ i, if ∃ n : ℤ, n*(q : ℤ)/(p i : ℤ)+r i=x then 1 else 0 : ℕ) =
      ∑ i, indicator q (p i) (r i : ZMod q) (x : ZMod q) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [integer_floor_indicator (ha.bounds i).1 (ha.bounds i).2]
    unfold indicator
    split <;> decide
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,fun x => ?_⟩
    have atX := (eqn (x.val : ℤ)).symm.trans (h (x.val : ℤ))
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using atX
  · rintro ⟨c,h⟩
    exact ⟨c,fun x => (eqn x).trans (h _)⟩

#print axioms integer_floor_indicator
#print axioms integerCover_iff

end FraenkelSixSet.General

namespace FraenkelSixSet.General

open Finset
open scoped BigOperators

private noncomputable def coefficient {q : ℕ} [NeZero q] (j : ZMod q)
    (f : ZMod q → ℂ) : ℂ := ∑ x, ZMod.stdAddChar (j*x) * f x

private theorem coefficient_const {q : ℕ} [NeZero q] (j : ZMod q) (hj : j ≠ 0) (c : ℂ) :
    coefficient j (fun _ => c) = 0 := by
  unfold coefficient
  rw [← Finset.sum_mul]
  have h : ∑ x : ZMod q, ZMod.stdAddChar (j*x) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hj)
  rw [h, zero_mul]

private theorem coefficient_shift {q : ℕ} [NeZero q] (j u : ZMod q) (f : ZMod q → ℂ) :
    coefficient j (fun x => f (x+u)) = ZMod.stdAddChar (-(j*u)) * coefficient j f := by
  unfold coefficient
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun x => ?_)
  change _ = ZMod.stdAddChar (-(j*u)) * (ZMod.stdAddChar (j*(x+u)) * f (x+u))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

private theorem gcd_saw {q p : ℕ} [NeZero q] (hp : p < q) (r x : ZMod q) :
    p.gcd q ∣ saw q p r x := by
  have e : -(p : ZMod q) * (x-r) = (p : ZMod q) * (r-x) := by ring
  unfold saw
  rw [e, ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hp, Nat.dvd_mod_iff (Nat.gcd_dvd_right ..)]
  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _

/-- An inverse shift changes the sawtooth by a constant and a single coset spike. -/
private theorem shifted_saw {q p : ℕ} [NeZero q] (hp : 0 < p) (hpq : p < q)
    (r u : ZMod q) (hu : (p : ZMod q)*u = (p.gcd q : ℕ)) (x : ZMod q) :
    (saw q p r (x+u) : ℤ) - (saw q p r x : ℤ) =
      (if saw q p r x = 0 then (q : ℤ) else 0) - (p.gcd q : ℕ) := by
  let g := p.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hp
  have hgq : g < q := (Nat.gcd_le_left q hp).trans_lt hpq
  let a : ZMod q := -(p : ZMod q) * (x-r)
  have e : -(p : ZMod q) * ((x+u)-r) = a-(g : ZMod q) := by
    change _ = -(p : ZMod q)*(x-r)-(p.gcd q : ℕ)
    rw [← hu]
    ring
  have hval : (g : ZMod q).val = g := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hgq]
  have hdiv : g ∣ a.val := gcd_saw hpq r x
  change ((-(p : ZMod q)*((x+u)-r)).val : ℤ) - (a.val : ℤ) =
    (if a.val = 0 then (q : ℤ) else 0) - (g : ℤ)
  rw [e]
  by_cases h : a.val = 0
  · have ha : a = 0 := (ZMod.val_eq_zero a).mp h
    have hn : (g : ZMod q) ≠ 0 := by
      intro h'
      have hh := congrArg ZMod.val h'
      simp [hval] at hh
      omega
    let _ : NeZero (g : ZMod q) := ⟨hn⟩
    rw [ite_eq_left h, ha, zero_sub, ZMod.val_neg_of_ne_zero, hval]
    simp only [ZMod.val_zero, Nat.cast_zero, Nat.cast_sub hgq.le]
    omega
  · rw [ite_eq_right h, ZMod.val_sub (by rw [hval]; exact Nat.le_of_dvd (Nat.pos_of_ne_zero h) hdiv),
      hval, Nat.cast_sub (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hdiv)]
    ring

private theorem spike_mass {q p : ℕ} [NeZero q] (hp : 0 < p) (hpq : p < q)
    (r u : ZMod q) (hu : (p : ZMod q)*u = (p.gcd q : ℕ)) :
    (∑ x : ZMod q, if saw q p r x = 0 then (1 : ℂ) else 0) = (p.gcd q : ℕ) := by
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (ZMod q))) rfl
    (fun x _ => shifted_saw hp hpq r u hu x)
  have hperm : (∑ x : ZMod q, (saw q p r (x+u) : ℤ)) = ∑ x, (saw q p r x : ℤ) :=
    Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)
  have hsp (x : ZMod q) : (if saw q p r x = 0 then (q : ℤ) else 0) =
      (q : ℤ) * (if saw q p r x = 0 then (1 : ℤ) else 0) := by split <;> simp
  simp only [Finset.sum_sub_distrib, hperm, sub_self, hsp, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have eq : (∑ x : ZMod q, if saw q p r x = 0 then (1 : ℤ) else 0) = (p.gcd q : ℕ) := by
    apply mul_left_cancel₀ hq
    linarith only [hsum]
  exact_mod_cast eq

private theorem magnitude_properties {q n : ℕ} (hn : 0 < n) (hnq : n < q) :
    0 < magnitude q n ∧ magnitude q n < q ∧
      (magnitude q n = n ∨ magnitude q n = q-n) ∧
      (magnitude q n).gcd q = n.gcd q := by
  unfold magnitude
  rw [Nat.mod_eq_of_lt hnq]
  by_cases h : n ≤ q-n
  · simp [min_eq_left h, hn, hnq]
  · rw [min_eq_right (by omega)]
    exact ⟨by omega, by omega, Or.inr rfl, Nat.gcd_self_sub_left hnq.le⟩

end FraenkelSixSet.General
namespace FraenkelSixSet.General

open Finset
open scoped BigOperators

private theorem inactive_coefficient {q p a : ℕ} [NeZero q] (hp : 0 < p) (_hpq : p < q)
    (r : ZMod q) (hin : ¬p.gcd q ∣ a) :
    coefficient (a : ZMod q) (fun x => (saw q p r x : ℂ)) = 0 := by
  let g := p.gcd q
  let t := q/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hp
  have htg : g*t = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ht : 0 < t := Nat.pos_of_ne_zero fun ht => NeZero.ne q (htg.symm.trans (by simp [ht]))
  obtain ⟨s,hs⟩ := Nat.gcd_dvd_left p q
  have e : p*t = q*s := by change p = g*s at hs; rw [hs, ← htg]; ring
  have hz : (p : ZMod q)*(t : ZMod q) = 0 := by rw [← Nat.cast_mul, e]; simp
  have hperiod : (fun x : ZMod q => (saw q p r (x+t) : ℂ)) = fun x => (saw q p r x : ℂ) := by
    funext x
    have hr : -(p : ZMod q)*((x+t)-r) = -(p : ZMod q)*(x-r) := by linear_combination -hz
    simp only [saw, hr]
  have hn : ZMod.stdAddChar (-((a : ZMod q)*(t : ZMod q))) ≠ 1 := by
    intro hx
    have hx' : -((a : ZMod q)*(t : ZMod q)) = 0 :=
      ZMod.injective_stdAddChar (hx.trans (AddChar.map_zero_eq_one _).symm)
    have hv : (a*t : ℕ) ≡ 0 [MOD q] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simpa using neg_eq_zero.mp hx'
    have hd : q ∣ a*t := Nat.modEq_zero_iff_dvd.mp hv
    rw [← htg] at hd
    exact hin (Nat.dvd_of_mul_dvd_mul_right ht hd)
  have hh := coefficient_shift (a : ZMod q) (t : ZMod q) (fun x => (saw q p r x : ℂ))
  rw [hperiod] at hh
  exact (mul_eq_zero.mp (by linear_combination -hh :
    (ZMod.stdAddChar (-((a : ZMod q)*(t : ZMod q)))-1) * coefficient (a : ZMod q)
      (fun x => (saw q p r x : ℂ)) = 0)).resolve_left (sub_ne_zero.mpr hn)

private theorem active_product {q p a : ℕ} [NeZero q] (hp : 0 < p) (hpq : p < q)
    (r u : ZMod q) (hu : (p : ZMod q)*u = (p.gcd q : ℕ))
    (hj : (a : ZMod q) ≠ 0) (ha : p.gcd q ∣ a) :
    (ZMod.stdAddChar (-((a : ZMod q)*u))-1) *
      coefficient (a : ZMod q) (fun x => (saw q p r x : ℂ)) =
      (q : ℂ) * ZMod.stdAddChar ((a : ZMod q)*r) * (p.gcd q : ℕ) := by
  let j : ZMod q := a
  let f (x : ZMod q) : ℂ := saw q p r x
  let spike (x : ZMod q) : ℂ := if saw q p r x = 0 then 1 else 0
  let g := p.gcd q
  have hmass : ∑ x, spike x = (g : ℂ) := spike_mass hp hpq r u hu
  have same (x : ZMod q) (hx : saw q p r x = 0) : j*x = j*r := by
    have hzero : (p : ZMod q)*(x-r) = 0 := by
      have := (ZMod.val_eq_zero _).mp hx
      simpa [neg_mul] using this
    obtain ⟨b,hb⟩ := ha
    have hj' : j = (g : ZMod q)*b := by
      change (a : ZMod q) = _
      rw [show a = g*b from hb, Nat.cast_mul]
    rw [hj', ← hu]
    linear_combination (u*(b : ZMod q))*hzero
  have de (x : ZMod q) : f (x+u)-f x = (q : ℂ)*spike x-(g : ℂ) := by
    have he := shifted_saw hp hpq r u hu x
    by_cases hzero : saw q p r x = 0 <;> simp only [f,spike,hzero,ite_true,ite_false,mul_one,mul_zero] at * <;>
      exact_mod_cast he
  have hv (x : ZMod q) :
      ZMod.stdAddChar (j*x)*f (x+u) - ZMod.stdAddChar (j*x)*f x =
        (q : ℂ)*ZMod.stdAddChar (j*r)*spike x-ZMod.stdAddChar (j*x)*(g : ℂ) := by
    have he := congrArg (fun z : ℂ => ZMod.stdAddChar (j*x)*z) (de x)
    by_cases hzero : saw q p r x = 0
    · rw [same x hzero] at he ⊢
      linear_combination he
    · have hh : spike x = 0 := by simp [spike, hzero]
      rw [hh] at he ⊢
      linear_combination he
  have H := Finset.sum_congr (s₁ := (Finset.univ : Finset (ZMod q))) rfl (fun x _ => hv x)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hmass] at H
  change coefficient j (fun x => f (x+u)) - coefficient j f =
    _ - coefficient j (fun _ => (g : ℂ)) at H
  rw [coefficient_shift, coefficient_const j hj] at H
  change (ZMod.stdAddChar (-(j*u))-1) * coefficient j f =
    (q : ℂ)*ZMod.stdAddChar (j*r)*(g : ℂ)
  linear_combination H

private theorem chord_neg {q : ℕ} [NeZero q] (z : ZMod q) :
    ‖ZMod.stdAddChar (-z)-1‖ = ‖ZMod.stdAddChar z-1‖ := by
  calc
    _ = ‖ZMod.stdAddChar z * (ZMod.stdAddChar (-z)-1)‖ := by
      rw [norm_mul]; simp [ZMod.stdAddChar_apply]
    _ = _ := by rw [mul_sub, ← AddChar.map_add_eq_mul]; simp [norm_sub_rev]

private theorem chord {q : ℕ} [NeZero q] (n : ℕ) :
    ‖ZMod.stdAddChar (n : ZMod q)-1‖ = 2 * Real.sin (Real.pi * magnitude q n / q) := by
  let v := n % q
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hv : v < q := Nat.mod_lt _ (NeZero.pos q)
  have castv : (n : ZMod q) = (v : ZMod q) := by simp [v]
  have E : ZMod.stdAddChar (v : ZMod q) =
      Complex.exp (Complex.I * ((2*Real.pi*(v : ℝ)/q : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hv]
    push_cast
    congr 1
    ring
  rw [castv, E, Complex.norm_exp_I_mul_ofReal_sub_one]
  have ht : 2*Real.pi*(v : ℝ)/q/2 = Real.pi*v/q := by ring
  rw [ht, Real.norm_eq_abs, abs_of_nonneg]
  · unfold magnitude
    change _ = 2*Real.sin (Real.pi*(min v (q-v) : ℕ)/q)
    by_cases h : v ≤ q-v
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega), Nat.cast_sub hv.le]
      rw [show Real.pi*((q : ℝ)-v)/q = Real.pi-Real.pi*v/q by field_simp,
        Real.sin_pi_sub]
  · apply mul_nonneg (by norm_num)
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    apply (div_le_iff₀ hq).2
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv.le) Real.pi_nonneg

end FraenkelSixSet.General
namespace FraenkelSixSet.General

open Finset
open scoped BigOperators

private theorem row_norm {q p a : ℕ} [NeZero q] (hp : 0 < p) (hpq : p < q)
    (ha : (a : ZMod q) ≠ 0) (r : ZMod q) :
    let b := magnitude q p
    ‖coefficient (a : ZMod q) (fun x => (saw q p r x : ℂ))‖ =
      if b.gcd q ∣ a then (q : ℝ)*(b.gcd q : ℕ) /
        (2*Real.sin (Real.pi*(distance q a b : ℝ)/q)) else 0 := by
  let b := magnitude q p
  obtain ⟨_,hbq,hbcase,hg⟩ := magnitude_properties hp hpq
  change b < q at hbq
  change b = p ∨ b = q-p at hbcase
  change b.gcd q = p.gcd q at hg
  let v := (b : ZMod q)⁻¹
  have hv : (b : ZMod q)*v = (p.gcd q : ℕ) := by
    simpa [v, ZMod.val_natCast, Nat.mod_eq_of_lt hbq, hg] using ZMod.mul_inv_eq_gcd (b : ZMod q)
  have hc : ‖ZMod.stdAddChar ((a : ZMod q)*v)-1‖ =
      2*Real.sin (Real.pi*(distance q a b : ℝ)/q) := by
    simpa only [distance, v, Nat.cast_mul, ZMod.natCast_zmod_val] using
      chord (q := q) (a*v.val)
  obtain ⟨u,hu,hch⟩ : ∃ u : ZMod q, (p : ZMod q)*u = (p.gcd q : ℕ) ∧
      ‖ZMod.stdAddChar (-((a : ZMod q)*u))-1‖ = 2*Real.sin (Real.pi*(distance q a b : ℝ)/q) := by
    rcases hbcase with h|h
    · exact ⟨v, h ▸ hv, (chord_neg _).trans hc⟩
    · have hbneg : (b : ZMod q) = -(p : ZMod q) := by rw [h, Nat.cast_sub hpq.le]; simp
      refine ⟨-v, ?_, ?_⟩
      · rw [hbneg] at hv
        simpa [neg_mul, mul_neg] using hv
      · simpa using hc
  change ‖coefficient (a : ZMod q) (fun x => (saw q p r x : ℂ))‖ =
    if b.gcd q ∣ a then (q : ℝ)*(b.gcd q : ℕ)/(2*Real.sin (Real.pi*(distance q a b : ℝ)/q)) else 0
  by_cases hd : b.gcd q ∣ a
  · rw [ite_eq_left hd]
    have he := congrArg norm (active_product hp hpq r u hu ha (by rwa [← hg]))
    have hh : ‖ZMod.stdAddChar ((a : ZMod q)*r)‖ = 1 := by simp [ZMod.stdAddChar_apply]
    simp only [norm_mul, hch, hh, mul_one, Complex.norm_natCast] at he
    have hpos : 0 < (q : ℝ)*(p.gcd q : ℕ) := by
      have hp' : 0 < p.gcd q := Nat.gcd_pos_of_pos_left q hp
      have hq' := NeZero.pos q
      positivity
    have hn : 2*Real.sin (Real.pi*(distance q a b : ℝ)/q) ≠ 0 := by
      intro e
      rw [e, zero_mul] at he
      linarith
    apply (eq_div_iff hn).mpr
    rw [mul_comm, hg]
    exact he
  · rw [ite_eq_right hd, inactive_coefficient hp hpq r (by rwa [← hg]), norm_zero]

private theorem self_distance {q a : ℕ} [NeZero q] (ha : 0 < a) (haq : a < q)
    (hhalf : 2*a ≤ q) : distance q a a = a.gcd q := by
  have hle := Nat.gcd_le_left q ha
  have hgq := hle.trans_lt haq
  have H := congrArg ZMod.val (ZMod.mul_inv_eq_gcd (a : ZMod q))
  simp only [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt haq, Nat.mod_eq_of_lt hgq] at H
  unfold distance magnitude
  rw [H, min_eq_left (by omega)]

theorem sine_rows {q : ℕ} {p : I → ℕ} {r : I → ZMod q} (ha : Admissible q p)
    (h : PotentialConstant q p r) : SineRows q p := by
  let _ : NeZero q := ⟨by have := ha.period; omega⟩
  intro k
  let a := magnitude q (p k)
  let b (i : I) := magnitude q (p i)
  let g := a.gcd q
  obtain ⟨ha0,haq,_,_⟩ := magnitude_properties (ha.bounds k).1 (ha.bounds k).2
  change 0 < a at ha0
  change a < q at haq
  have hn : (a : ZMod q) ≠ 0 := by
    intro e
    have he := congrArg ZMod.val e
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt haq, ha0.ne'] at he
  let W (i : I) := coefficient (a : ZMod q) (fun x => (saw q (p i) (r i) x : ℂ))
  have hs : ∑ i, W i = 0 := by
    have eq (x : ZMod q) : (∑ i, (saw q (p i) (r i) x : ℂ)) =
        ∑ i, (saw q (p i) (r i) 0 : ℂ) := by exact_mod_cast h x
    unfold W coefficient
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, eq]
    exact coefficient_const (a : ZMod q) hn _
  let V (i : I) : ℂ := if i=k then 0 else W i
  have H (i : I) : W i = (if i=k then W k else 0) + V i := by
    by_cases e : i=k <;> simp [V,e]
  have e : W k + ∑ i, V i = 0 := by
    have H' := Finset.sum_congr (s₁ := (Finset.univ : Finset I)) rfl (fun i _ => H i)
    simpa [Finset.sum_add_distrib, hs] using H'.symm
  have ht : ‖W k‖ ≤ ∑ i, if i=k then 0 else ‖W i‖ := by
    calc
      _ = ‖-(∑ i, V i)‖ := congrArg norm (eq_neg_of_add_eq_zero_left e)
      _ = ‖∑ i, V i‖ := norm_neg _
      _ ≤ ∑ i, ‖V i‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl (fun i _ => by by_cases h' : i=k <;> simp [V,h'])
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q ha0
  have hgl : g < q := (Nat.gcd_le_left q ha0).trans_lt haq
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hpi : 0 < Real.sin (Real.pi * (g : ℝ) / q) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hq).mpr ?_)
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hgl) Real.pi_pos
  let D := 2*Real.sin (Real.pi*(g : ℝ)/q)/((q : ℝ)*g)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have ht' (i : I) : D*‖W i‖ = sineEntry q a (b i) := by
    have he := row_norm (ha.bounds i).1 (ha.bounds i).2 hn (r i)
    change ‖W i‖ = if (b i).gcd q ∣ a then (q : ℝ)*((b i).gcd q : ℕ) /
      (2*Real.sin (Real.pi*(distance q a (b i) : ℝ)/q)) else 0 at he
    rw [he]
    unfold sineEntry
    by_cases h' : (b i).gcd q ∣ a
    · rw [ite_eq_left h', ite_eq_left h']
      change _ = ((b i).gcd q : ℕ) / (g : ℝ) * Real.sin (Real.pi*g/q) /
        Real.sin (Real.pi*(distance q a (b i) : ℝ)/q)
      by_cases hz : Real.sin (Real.pi*(distance q a (b i) : ℝ)/q) = 0
      · simp [hz]
      · dsimp only [D]
        field_simp [hq.ne', hg'.ne', hz]
    · simp [h']
  have hhalf : 2*a ≤ q := by
    dsimp [a, magnitude]
    rw [Nat.mod_eq_of_lt (ha.bounds k).2]
    omega
  have hself : D*‖W k‖ = 1 := by
    rw [ht']
    change sineEntry q a a = 1
    rw [sineEntry, ite_eq_left (Nat.gcd_dvd_left ..), self_distance ha0 haq hhalf]
    change (g : ℝ)/g * Real.sin (Real.pi*g/q) / Real.sin (Real.pi*g/q) = 1
    rw [div_self hg'.ne', one_mul, div_self hpi.ne']
  rw [← hself]
  refine (mul_le_mul_of_nonneg_left ht hD).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases eq : i=k <;> simp [eq,ht',a,b]

#print axioms sine_rows

end FraenkelSixSet.General

namespace FraenkelSixSet.General

open Finset
open scoped BigOperators

/-- An upper bound for a single reduced sine ratio at distance d. -/
noncomputable def sineEnvelope (q d : ℕ) : ℝ :=
  6*(q:ℝ)^2 / ((d:ℝ)*(6*(q:ℝ)^2-10*(d:ℝ)^2))

private theorem pi_sq_lt_ten : Real.pi ^ 2 < 10 := by
  nlinarith [Real.pi_lt_d2, Real.pi_pos,
    mul_pos (sub_pos.mpr Real.pi_lt_d2) (add_pos Real.pi_pos (show (0:ℝ) < 3.15 by norm_num))]

/-- First replace the distance by a smaller distance on the increasing
half-period, then replace the period by its smaller fixed lower bound. -/
theorem sine_ratio_upper {Q q d e : ℕ} (hQ : 0 < Q) (hq : Q ≤ q)
    (hd : 0 < d) (hde : d ≤ e) (hhalf : 2*e ≤ q) (hbase : 2*d ≤ Q) (g : ℕ) :
    Real.sin (Real.pi * g / q) / Real.sin (Real.pi * e / q) ≤
      (g:ℝ) * sineEnvelope Q d := by
  let x : ℝ := Real.pi / q
  have Qp : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have qp : 0 < (q:ℝ) := by exact_mod_cast lt_of_lt_of_le hQ hq
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have ep : 0 < (e:ℝ) := by exact_mod_cast lt_of_lt_of_le hd hde
  have xp : 0 < x := div_pos Real.pi_pos qp
  have Qq : (Q:ℝ) ≤ q := by exact_mod_cast hq
  have de : (d:ℝ) ≤ e := by exact_mod_cast hde
  have eq : 2*(e:ℝ) ≤ q := by exact_mod_cast hhalf
  have dQ : 2*(d:ℝ) ≤ Q := by exact_mod_cast hbase
  have xq : x*(q:ℝ) = Real.pi := div_mul_cancel₀ _ qp.ne'
  have exhalf : (e:ℝ)*x ≤ Real.pi/2 := by nlinarith [mul_nonneg xp.le (sub_nonneg.mpr eq)]
  have dxle : (d:ℝ)*x ≤ (e:ℝ)*x := mul_le_mul_of_nonneg_right de xp.le
  have hsine : Real.sin ((d:ℝ)*x) ≤ Real.sin ((e:ℝ)*x) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos,mul_pos dp xp]) exhalf dxle
  have hspos : 0 < Real.sin ((d:ℝ)*x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have xQ : x*(Q:ℝ) ≤ Real.pi := by nlinarith [mul_nonneg xp.le (sub_nonneg.mpr Qq)]
  have hx2 : x^2*(Q:ℝ)^2 ≤ 10 := by
    nlinarith [sq_nonneg (x*Q), pi_sq_lt_ten,
      mul_nonneg (sub_nonneg.mpr xQ) (by positivity : 0 ≤ Real.pi+x*Q)]
  have hd2 : ((d:ℝ)*x)^2 ≤ 10*(d:ℝ)^2/(Q:ℝ)^2 := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (sq_nonneg (d:ℝ)) (sub_nonneg.mpr hx2)]
  have poly : 0 < 6*(Q:ℝ)^2-10*(d:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr dQ) (by positivity : 0 ≤ (Q:ℝ)+2*d),
      sq_pos_of_pos dp]
  have hxsin : x*(d:ℝ)*(1-10*(d:ℝ)^2/(6*(Q:ℝ)^2)) ≤ Real.sin ((d:ℝ)*x) := by
    apply le_trans _ (Real.sin_ge_sub_cube (by positivity))
    have hyp := mul_nonneg (by positivity : 0 ≤ (d:ℝ)*x) (sub_nonneg.mpr hd2)
    linear_combination hyp / 6
  have envelope : x / Real.sin ((e:ℝ)*x) ≤ sineEnvelope Q d := by
    apply (div_le_iff₀ (hspos.trans_le hsine)).2
    unfold sineEnvelope
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos dp poly)]
    have hl := hxsin.trans hsine
    field_simp at hl
    rw [mul_comm x (e:ℝ)] at hl
    nlinarith
  have hnum := Real.sin_le (show 0 ≤ (g:ℝ)*x by positivity)
  have mulx (a : ℕ) : Real.pi * a / q = (a:ℝ)*x := by dsimp [x]; ring
  rw [mulx g, mulx e]
  calc
    _ ≤ ((g:ℝ)*x) / Real.sin ((e:ℝ)*x) :=
      div_le_div_of_nonneg_right hnum (hspos.trans_le hsine).le
    _ = (g:ℝ)*(x/Real.sin ((e:ℝ)*x)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left envelope (by positivity)

private theorem envelope_pair :
    sineEnvelope 8 2 + sineEnvelope 8 3 < 1 := by norm_num [sineEnvelope]

private theorem envelope_four :
    sineEnvelope 34 3 + sineEnvelope 34 4 + sineEnvelope 34 5 + sineEnvelope 34 6 < 1 := by
  norm_num [sineEnvelope]

private theorem envelope_five :
    sineEnvelope 34 4 + sineEnvelope 34 5 + sineEnvelope 34 6 + sineEnvelope 34 7 +
      sineEnvelope 34 8 < 1 := by norm_num [sineEnvelope]

private theorem mag_half (q a : ℕ) : 2*magnitude q a ≤ q := by
  unfold magnitude
  by_cases h : q = 0
  · simp [h]
  have ha := Nat.mod_lt a (Nat.pos_of_ne_zero h)
  omega

private theorem mag_pos {q a : ℕ} (ha : 0 < a) (haq : a < q) : 0 < magnitude q a := by
  unfold magnitude
  rw [Nat.mod_eq_of_lt haq]
  omega

private theorem gcd_mag {q a : ℕ} (ha : a < q) :
    (magnitude q a).gcd q = a.gcd q := by
  unfold magnitude
  rw [Nat.mod_eq_of_lt ha]
  rcases le_total a (q-a) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.gcd_self_sub_left ha.le, Nat.gcd_comm]

private theorem mag_sign {q a : ℕ} (hq : 0 < q) :
    (magnitude q a : ZMod q) = a ∨ (magnitude q a : ZMod q) = -a := by
  have hm := (ZMod.natCast_eq_natCast_iff (a%q) a q).2 (by simp [Nat.ModEq])
  unfold magnitude
  rcases le_total (a%q) (q-a%q) with h|h
  · exact Or.inl (by simpa only [min_eq_left h] using hm)
  · right
    rw [min_eq_right h, Nat.cast_sub (Nat.mod_lt a hq).le, ZMod.natCast_self, zero_sub, hm]

private theorem mag_of_sign {q a b : ℕ} (hq : 0 < q)
    (h : (a:ZMod q) = b ∨ (a:ZMod q) = -b) : magnitude q a = magnitude q b := by
  let : NeZero q := ⟨hq.ne'⟩
  unfold magnitude
  rw [← ZMod.val_natCast q a, ← ZMod.val_natCast q b]
  rcases h with h|h
  · rw [h]
  · rw [h, ZMod.neg_val]
    by_cases hz : (b : ZMod q) = 0
    · simp [hz]
    · rw [ite_eq_right hz]
      have := ZMod.val_lt (b : ZMod q)
      omega

private theorem mag_fold {g t a : ℕ} :
    magnitude (g*t) (g*a) = g*magnitude t a := by
  simp only [magnitude, Nat.mul_mod_mul_left, ← Nat.mul_sub_left_distrib]
  rcases le_total (a%t) (t-a%t) with h|h
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left g h)]
  · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left g h)]

private theorem inv_reduced {q b g : ℕ} (hb : b < q) (hg : b.gcd q = g) :
    ((b/g : ℕ) : ZMod (q/g)) * ((((b : ZMod q)⁻¹).val : ℕ) : ZMod (q/g)) = 1 := by
  have gp : 0 < g := hg ▸ Nat.gcd_pos_of_pos_right b (by omega)
  have gb : g ∣ b := hg ▸ Nat.gcd_dvd_left b q
  have gq : g ∣ q := hg ▸ Nat.gcd_dvd_right b q
  let u := ((b : ZMod q)⁻¹).val
  have H : (b*u) ≡ g [MOD q] := (ZMod.natCast_eq_natCast_iff ..).1 (by
    have : NeZero q := ⟨by omega⟩
    simp only [Nat.cast_mul, u, ZMod.natCast_zmod_val, ZMod.mul_inv_eq_gcd,
      ZMod.val_natCast_of_lt hb, hg])
  have H' : g*((b/g)*u) ≡ g*1 [MOD g*(q/g)] := by
    simpa only [← Nat.mul_assoc, Nat.mul_div_cancel' gb, Nat.mul_div_cancel' gq, Nat.mul_one] using H
  have Hr := (ZMod.natCast_eq_natCast_iff ..).2 (Nat.ModEq.mul_left_cancel' gp.ne' H')
  simpa only [Nat.cast_one, Nat.cast_mul, u] using Hr

private theorem dist_reduced {q a b g : ℕ} (ga : g ∣ a) (gq : g ∣ q) :
    distance q a b = g * magnitude (q/g) ((a/g)*((b : ZMod q)⁻¹).val) := by
  unfold distance
  conv_lhs =>
    congr
    · rw [← Nat.mul_div_cancel' gq]
    · rw [← Nat.mul_div_cancel' ga, Nat.mul_assoc]
  exact mag_fold

private theorem dist_pos {q a b : ℕ} (hap : 0 < a) (ha : a < q) (hb : b < q)
    (ga : b.gcd q ∣ a) : 0 < distance q a b := by
  let g := b.gcd q
  let t := q/g
  let u := ((b : ZMod q)⁻¹).val
  have gp : 0 < g := Nat.gcd_pos_of_pos_right b (by omega)
  have gq : g ∣ q := Nat.gcd_dvd_right b q
  have qeq : g*t = q := Nat.mul_div_cancel' gq
  have aeq : g*(a/g) = a := Nat.mul_div_cancel' ga
  have atp : 0 < a/g := by by_contra! h; rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at aeq; omega
  have alt : a/g < t := by
    exact (Nat.mul_lt_mul_left gp).mp (by simpa only [qeq,aeq] using ha : g*(a/g) < g*t)
  have tp : 0 < t := by omega
  have : NeZero t := ⟨tp.ne'⟩
  have zne : ((a/g : ℕ) : ZMod t) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val hz
    simp only [ZMod.val_natCast_of_lt alt, ZMod.val_zero] at hv
    omega
  have inv := inv_reduced (g:=g) hb rfl
  have zz : (((a/g)*u : ℕ) : ZMod t) ≠ 0 := by
    rw [Nat.cast_mul]
    intro hz
    apply zne
    calc
      _ = (((a/g : ℕ):ZMod t) * u) * (b/g : ℕ) := by
        rw [mul_assoc, mul_comm (u : ZMod t), inv, mul_one]
      _ = 0 := by rw [hz, zero_mul]
  rw [dist_reduced ga gq]
  apply Nat.mul_pos gp
  by_contra! he
  have ee := Nat.eq_zero_of_le_zero he
  rcases mag_sign (a := (a/g)*u) tp with h|h
  · exact zz (by rw [ee, Nat.cast_zero] at h; exact h.symm)
  · exact zz (by rw [ee, Nat.cast_zero] at h; simpa using congrArg Neg.neg h.symm)

private theorem grid_entry_upper {q a b : ℕ} (hap : 0 < a) (ha : a < q) (hb : b < q) :
    (scale:ℝ) * sineEntry q a b ≤ (gridEntry q a b : ℝ) := by
  unfold sineEntry gridEntry
  dsimp only
  by_cases h : b.gcd q ∣ a
  · rw [ite_eq_left h, ite_eq_left h]
    let d := distance q a b
    let D := d*(6*q*q-10*d*d)
    let N := scale*(b.gcd q)*6*q*q
    have dp : 0 < d := dist_pos hap ha hb h
    have dh : 2*d ≤ q := mag_half q _
    have qp : 0 < q := by omega
    have gap : 10*d*d < 6*q*q := by
      have H := Nat.mul_le_mul dh dh
      nlinarith [Nat.mul_pos dp dp]
    have Dp : 0 < D := Nat.mul_pos dp (Nat.sub_pos_of_lt gap)
    have Div : N ≤ D*((N+D-1)/D) := by
      have hh := Nat.div_add_mod (N+D-1) D
      have hm := Nat.mod_lt (N+D-1) Dp
      omega
    have Gr : (N:ℝ) ≤ (D:ℝ) * (((N+D-1)/D : ℕ):ℝ) := by exact_mod_cast Div
    have ga : 0 < ((a.gcd q:ℕ):ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right a qp
    have rat := sine_ratio_upper (Q:=q) qp le_rfl dp (e:=d) le_rfl dh dh (a.gcd q)
    have hmul := mul_le_mul_of_nonneg_left rat (show 0 ≤ (scale:ℝ) * ((b.gcd q:ℕ):ℝ) /
      ((a.gcd q:ℕ):ℝ) by positivity)
    have Den : (D:ℝ) = (d:ℝ)*(6*(q:ℝ)^2-10*(d:ℝ)^2) := by
      dsimp [D]
      rw [Nat.cast_mul, Nat.cast_sub gap.le]
      push_cast
      ring
    have DH : 0 < (D:ℝ) := by exact_mod_cast Dp
    have cap : (scale:ℝ)*((b.gcd q:ℕ):ℝ)*sineEnvelope q d ≤ (((N+D-1)/D:ℕ):ℝ) := by
      unfold sineEnvelope
      rw [← Den, ← mul_div_assoc, div_le_iff₀ DH]
      dsimp [N] at Gr
      push_cast at Gr
      nlinarith
    change (scale:ℝ) * (((b.gcd q:ℕ):ℝ)/((a.gcd q:ℕ):ℝ) *
      Real.sin (Real.pi*(a.gcd q)/q)/Real.sin (Real.pi*d/q)) ≤ (((N+D-1)/D:ℕ):ℝ)
    apply le_trans _ cap
    convert hmul using 1 <;> field_simp
  · simp [h]

/-- Every necessary real Fourier row implies the corresponding rounded integer row. -/
theorem grid_rows {q : ℕ} {p : I → ℕ} (ha : Admissible q p) (h : SineRows q p) : GridRows q p := by
  intro k
  have qs := ha.period
  have bh (i : I) : 0 < magnitude q (p i) ∧ magnitude q (p i) < q :=
    ⟨mag_pos (ha.bounds i).1 (ha.bounds i).2, by have := mag_half q (p i); omega⟩
  have H := mul_le_mul_of_nonneg_left (h k) (by positivity : 0 ≤ (scale:ℝ))
  rw [mul_one, mul_sum] at H
  have K : (scale:ℝ) ≤ ∑ i, (↑(if i=k then 0 else
      gridEntry q (magnitude q (p k)) (magnitude q (p i))) : ℝ) := by
    apply H.trans
    apply sum_le_sum
    intro i _
    by_cases hi : i = k
    · simp [hi]
    · simp only [ite_eq_right hi]
      exact grid_entry_upper (bh k).1 (bh k).2 (bh i).2
  exact_mod_cast K

private abbrev mark (q : ℕ) (p : I → ℕ) (i : I) := magnitude q (p i)

private theorem mark_inj {q : ℕ} {p : I → ℕ} (ha : Admissible q p) :
    Function.Injective (mark q p) := by
  classical
  intro i j hij
  by_contra hn
  have neq : p i ≠ p j := fun h => hn (ha.distinct h)
  have hv : ({i,j}:Finset I) ≠ univ := by
    intro he
    have C := congrArg Finset.card he
    simp [hn] at C
  have H := ha.proper {i,j} ⟨i,by simp⟩ hv
  have hi := (ha.bounds i).2
  have hj := (ha.bounds j).2
  simp only [mark, magnitude, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij
  apply H
  rw [sum_pair hn, show p i+p j=q by omega]

private abbrev groupG (q : ℕ) (p : I → ℕ) (i : I) := (p i).gcd q

private abbrev fiber (q : ℕ) (p : I → ℕ) (g : ℕ) : Finset I :=
  univ.filter (fun i => groupG q p i = g)

private theorem group_dvd_mark {q : ℕ} {p : I → ℕ} (ha : Admissible q p) (i : I) :
    groupG q p i ∣ mark q p i := by
  change (p i).gcd q ∣ magnitude q (p i)
  rw [← gcd_mag (ha.bounds i).2]
  exact Nat.gcd_dvd_left _ _

private theorem mark_lt {q : ℕ} {p : I → ℕ} (ha : Admissible q p) (i : I) : mark q p i < q := by
  change magnitude q (p i) < q
  have := mag_half q (p i)
  have := ha.period
  omega

private abbrev other (q : ℕ) (p : I → ℕ) (k : I) := (fiber q p (groupG q p k)).erase k

private def redDist (q : ℕ) (p : I → ℕ) (k i : I) : ℕ :=
  let g := groupG q p k
  magnitude (q/g) ((mark q p k/g)*((mark q p i : ZMod q)⁻¹).val)

private theorem mag_fix {q a : ℕ} (hp : 0 < q) (ha : 2*a ≤ q) : magnitude q a = a := by
  unfold magnitude
  rw [Nat.mod_eq_of_lt (by omega), min_eq_left (by omega)]

private theorem red_facts {q : ℕ} {p : I → ℕ} (ha : Admissible q p) (k i : I)
    (hi : groupG q p i = groupG q p k) :
    let g := groupG q p k
    let t := q/g
    let D := redDist q p k i
    0 < D ∧ 2*D ≤ t ∧
      ((((mark q p i/g : ℕ) : ZMod t) * (D : ZMod t) = (mark q p k/g : ℕ)) ∨
       (((mark q p i/g : ℕ) : ZMod t) * (D : ZMod t) = -(mark q p k/g : ℕ))) := by
  dsimp only
  let g := groupG q p k
  let t := q/g
  let A := mark q p k/g
  let B := mark q p i/g
  let u := ((mark q p i : ZMod q)⁻¹).val
  have hq : 0 < q := by have := ha.period; omega
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have bi : (mark q p i).gcd q = g := (gcd_mag (ha.bounds i).2).trans hi
  have ak : (mark q p k).gcd q = g := gcd_mag (ha.bounds k).2
  have ba := mag_half q (p i)
  have aa := mag_half q (p k)
  have bl := mark_lt ha i
  have al := mark_lt ha k
  have ga : g ∣ mark q p k := ak ▸ Nat.gcd_dvd_left _ _
  have gq : g ∣ q := ak ▸ Nat.gcd_dvd_right _ _
  have tp : 0 < t := Nat.div_pos (Nat.le_of_dvd hq gq) gp
  have H := inv_reduced (g:=g) bl bi
  have e : distance q (mark q p k) (mark q p i) = g*redDist q p k i := dist_reduced ga gq
  have Dp := dist_pos (mag_pos (ha.bounds k).1 (ha.bounds k).2) al bl (bi ▸ ga)
  rw [e] at Dp
  refine ⟨Nat.pos_of_mul_pos_left Dp, mag_half _ _, ?_⟩
  rcases mag_sign (a:=A*u) tp with hs|hs
  · left
    change (B:ZMod t) * (magnitude t (A*u) : ZMod t) = A
    rw [hs, Nat.cast_mul, mul_left_comm, H, mul_one]
  · right
    change (B:ZMod t) * (magnitude t (A*u) : ZMod t) = -A
    rw [hs, mul_neg, Nat.cast_mul, mul_left_comm, H, mul_one]

private theorem reduced_mark_half {q : ℕ} {p : I → ℕ} (ha : Admissible q p) (i : I) :
    2*(mark q p i/groupG q p i) ≤ q/groupG q p i := by
  let g := groupG q p i
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ (by have := ha.period; omega)
  have ga : g ∣ mark q p i := group_dvd_mark ha i
  have gq : g ∣ q := Nat.gcd_dvd_right _ _
  apply (Nat.mul_le_mul_left_iff gp).mp
  change g*(2*(mark q p i/g)) ≤ g*(q/g)
  rw [Nat.mul_left_comm, Nat.mul_div_cancel' ga, Nat.mul_div_cancel' gq]
  exact mag_half _ _

private theorem red_dist_inj {q : ℕ} {p : I → ℕ} (ha : Admissible q p) (k : I) :
    Set.InjOn (redDist q p k) (fiber q p (groupG q p k) : Set I) := by
  intro i hi j hj he
  have gi := (mem_filter.mp hi).2
  have gj := (mem_filter.mp hj).2
  let g := groupG q p k
  let t := q/g
  let D := redDist q p k i
  have hq : 0 < q := by have := ha.period; omega
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have gq : g ∣ q := Nat.gcd_dvd_right _ _
  have tp : 0 < t := Nat.div_pos (Nat.le_of_dvd hq gq) gp
  let A : ZMod t := (mark q p k/g : ℕ)
  let Bi : ZMod t := (mark q p i/g : ℕ)
  let Bj : ZMod t := (mark q p j/g : ℕ)
  have hi' : Bi*(D:ZMod t) = A ∨ Bi*(D:ZMod t) = -A := (red_facts ha k i gi).2.2
  have hj' : Bj*(D:ZMod t) = A ∨ Bj*(D:ZMod t) = -A := by
    simpa only [D, he] using (red_facts ha k j gj).2.2
  have acop : (mark q p k/g).Coprime t := by
    have ek : (mark q p k).gcd q = g := gcd_mag (ha.bounds k).2
    simpa only [t, ek] using (Nat.coprime_div_gcd_div_gcd
      (m:=mark q p k) (n:=q) (Nat.gcd_pos_of_pos_right _ hq))
  have au : IsUnit A := (ZMod.isUnit_iff_coprime _ _).2 acop
  have du : IsUnit (D:ZMod t) := by
    rcases hi' with eq|eq
    · exact isUnit_of_mul_isUnit_right (eq.symm ▸ au)
    · exact isUnit_of_mul_isUnit_right (eq.symm ▸ au.neg)
  have AB : Bi = Bj ∨ Bi = -Bj := by
    rcases hi' with h1|h1 <;> rcases hj' with h2|h2
    · left; exact du.mul_right_cancel (h1.trans h2.symm)
    · right; apply du.mul_right_cancel; rw [neg_mul,h2,neg_neg,h1]
    · right; apply du.mul_right_cancel; rw [neg_mul,h2,h1]
    · left; exact du.mul_right_cancel (h1.trans h2.symm)
  have rr := mag_of_sign (a:=mark q p i/g) (b:=mark q p j/g) tp AB
  have ih := reduced_mark_half ha i
  have jh := reduced_mark_half ha j
  rw [gi] at ih
  rw [gj] at jh
  rw [mag_fix tp ih, mag_fix tp jh] at rr
  have di : g ∣ mark q p i := by simpa only [gi] using group_dvd_mark ha i
  have dj : g ∣ mark q p j := by simpa only [gj] using group_dvd_mark ha j
  change mark q p i/g = mark q p j/g at rr
  apply mark_inj ha
  calc
    _ = g*(mark q p i/g) := (Nat.mul_div_cancel' di).symm
    _ = g*(mark q p j/g) := congrArg (g*·) rr
    _ = _ := Nat.mul_div_cancel' dj

private abbrev ds (q : ℕ) (p : I → ℕ) (k : I) := (other q p k).image (redDist q p k)

private theorem self_one {q : ℕ} {p : I → ℕ} (ha : Admissible q p) (k : I) :
    redDist q p k k = 1 := by
  let g := groupG q p k
  let t := q/g
  have hq : 0 < q := by have := ha.period; omega
  have hmk := mag_half q (p k)
  have bl := mark_lt ha k
  have inv := inv_reduced (g:=g) bl (gcd_mag (ha.bounds k).2)
  have hr := red_facts ha k k rfl
  have ht : 2 ≤ t := by change 2 ≤ q / groupG q p k; omega
  apply (mag_of_sign (q:=t) (a:=(mark q p k/g)*((mark q p k:ZMod q)⁻¹).val)
    (b:=1) (by omega) (Or.inl (by simpa only [Nat.cast_mul,Nat.cast_one] using inv))).trans
  exact mag_fix (by omega) (by omega)

private theorem ds_info {q : ℕ} {p : I → ℕ} (ha : Admissible q p) (k : I) :
    (ds q p k).card+1 = (fiber q p (groupG q p k)).card ∧
      ∀ d ∈ ds q p k, 2 ≤ d ∧ 2*d ≤ q/groupG q p k := by
  classical
  have kk : k ∈ fiber q p (groupG q p k) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  constructor
  · rw [ds, card_image_of_injOn (fun a ha' b hb' e => red_dist_inj ha k
      (mem_erase.mp ha').2 (mem_erase.mp hb').2 e), card_erase_of_mem kk]
    have hp := card_pos.mpr (show (fiber q p (groupG q p k)).Nonempty from ⟨k,kk⟩)
    omega
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    have hi' := mem_erase.mp hi
    have H := red_facts ha k i (mem_filter.mp hi'.2).2
    have hn : redDist q p k i ≠ 1 := by
      intro e
      exact hi'.1 (red_dist_inj ha k hi'.2 kk (e.trans (self_one ha k).symm))
    exact ⟨by omega,H.2.1⟩

private def minimalRow (q : ℕ) (p : I → ℕ) (k : I) : Prop :=
  ∀ i, groupG q p i ∣ groupG q p k → groupG q p i = groupG q p k

private noncomputable def reducedEntry (t d : ℕ) :=
  Real.sin (Real.pi / t) / Real.sin (Real.pi * d / t)

private theorem reduced_row {q : ℕ} {p : I → ℕ} (ha : Admissible q p)
    (h : SineRows q p) (k : I) (hm : minimalRow q p k) :
    1 ≤ ∑ d ∈ ds q p k, reducedEntry (q/groupG q p k) d := by
  classical
  let g := groupG q p k
  let t := q/g
  have hq : 0 < q := by have := ha.period; omega
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have gq : g ∣ q := Nat.gcd_dvd_right _ _
  have Gp : (g:ℝ) ≠ 0 := by exact_mod_cast gp.ne'
  have hgr : (q:ℝ) = (g:ℝ)*(t:ℝ) := by exact_mod_cast (Nat.mul_div_cancel' gq).symm
  have gmk : (mark q p k).gcd q = g := gcd_mag (ha.bounds k).2
  have gda : g ∣ mark q p k := group_dvd_mark ha k
  apply (h k).trans_eq
  rw [ds, sum_image (fun i hi j hj e => red_dist_inj ha k
    (mem_erase.mp hi).2 (mem_erase.mp hj).2 e)]
  have outside (i : I) (hi : i ∉ other q p k) :
      (if i=k then 0 else sineEntry q (mark q p k) (mark q p i)) = 0 := by
    by_cases he : i = k
    · simp [he]
    have dif : groupG q p i ≠ g := fun e => hi (mem_erase.mpr ⟨he,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
    have ndi : ¬ groupG q p i ∣ mark q p k := by
      intro v
      exact dif (hm i (by
        change groupG q p i ∣ (p k).gcd q
        rw [← gcd_mag (ha.bounds k).2]
        exact Nat.dvd_gcd v (Nat.gcd_dvd_right _ _)))
    have eg : (mark q p i).gcd q = groupG q p i := gcd_mag (ha.bounds i).2
    simp only [ite_eq_right he, sineEntry, eg, ite_eq_right ndi]
  calc
    _ = ∑ i ∈ other q p k, (if i=k then 0 else sineEntry q (mark q p k) (mark q p i)) :=
      (sum_subset (subset_univ _) (fun i _ hi => outside i hi)).symm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      symm
      have hi' := mem_erase.mp hi
      have e : groupG q p i = g := (mem_filter.mp hi'.2).2
      have gmi : (mark q p i).gcd q = g := (gcd_mag (ha.bounds i).2).trans e
      have dist := dist_reduced (a:=mark q p k) (b:=mark q p i) gda gq
      simp only [sineEntry, gmk, gmi, ite_eq_left gda, div_self Gp, one_mul,
        reducedEntry, ite_eq_right hi'.1]
      change Real.sin (Real.pi/(t:ℝ))/Real.sin (Real.pi*(redDist q p k i)/(t:ℝ)) = _
      rw [show distance q (mark q p k) (mark q p i) = g*redDist q p k i from dist]
      push_cast
      rw [hgr]
      congr 2 <;> field_simp

private theorem sorted_bound (S : Finset ℕ) (t Q a l : ℕ) (hQ : 0 < Q) (ht : Q ≤ t)
    (ha : 0 < a) (hc : S.card ≤ l) (hb : 2*(a+l-1) ≤ Q)
    (hs : ∀ d ∈ S, a ≤ d ∧ 2*d ≤ t) :
    ∑ d ∈ S, reducedEntry t d ≤ ∑ i ∈ range l, sineEnvelope Q (a+i) := by
  let e := S.orderIsoOfFin rfl
  have index (n : ℕ) : ∀ i : Fin S.card, i.val=n → a+n ≤ (e i).val := by
    induction n with
    | zero =>
      intro i _
      exact (hs _ (e i).property).1
    | succ n ih =>
      intro i hi
      let j : Fin S.card := ⟨n,by have := i.isLt; omega⟩
      have lt : j < i := by change n < i.val; omega
      have a1 := ih j rfl
      have a2 : (e j).val < (e i).val := e.strictMono lt
      omega
  calc
    _ = ∑ i : Fin S.card, reducedEntry t (e i).val := by
      rw [← S.sum_coe_sort]
      exact (e.toEquiv.sum_comp _).symm
    _ ≤ ∑ i : Fin S.card, sineEnvelope Q (a+i.val) := by
      apply sum_le_sum
      intro i _
      have z := sine_ratio_upper hQ ht (d:=a+i.val) (by omega) (index i.val i rfl)
        (hs _ (e i).property).2 (by have := i.isLt; omega) 1
      simpa [reducedEntry] using z
    _ = ∑ i ∈ range S.card, sineEnvelope Q (a+i) :=
      Fin.sum_univ_eq_sum_range (fun i => sineEnvelope Q (a+i)) S.card
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hc)
      intro i hi _
      have ip := mem_range.mp hi
      have lim : 2*(a+i) ≤ Q := by omega
      have lm : 2*((a+i:ℕ):ℝ) ≤ Q := by exact_mod_cast lim
      have ap : (0:ℝ) ≤ (a+i:ℕ) := by positivity
      have non : 0 ≤ 6*(Q:ℝ)^2-10*((a+i:ℕ):ℝ)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr lm)
          (show 0 ≤ (Q:ℝ)+2*((a+i:ℕ):ℝ) by positivity), sq_nonneg ((a+i:ℕ):ℝ)]
      exact div_nonneg (by positivity) (mul_nonneg ap non)

private theorem one_entry_lt {t d : ℕ} (hd : 2 ≤ d) (hh : 2*d ≤ t) :
    reducedEntry t d < 1 := by
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
  let x : ℝ := Real.pi/t
  have xp : 0 < x := div_pos Real.pi_pos tp
  have dd : 1 < (d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have ht : 2*(d:ℝ) ≤ t := by exact_mod_cast hh
  have xq : x*(t:ℝ) = Real.pi := div_mul_cancel₀ _ tp.ne'
  have dx : (d:ℝ)*x ≤ Real.pi/2 := by nlinarith [mul_nonneg xp.le (sub_nonneg.mpr ht)]
  have lt : x < (d:ℝ)*x := by nlinarith [mul_pos (sub_pos.mpr dd) xp]
  have H := Real.strictMonoOn_sin (a:=x) (b:=(d:ℝ)*x) (by constructor <;> linarith [Real.pi_pos])
    (by constructor <;> linarith [Real.pi_pos]) lt
  have pos := Real.sin_pos_of_pos_of_lt_pi (show 0<(d:ℝ)*x by positivity)
    (by linarith [Real.pi_pos])
  unfold reducedEntry
  rw [show Real.pi*(d:ℝ)/(t:ℝ)=(d:ℝ)*x by dsimp [x];ring, div_lt_one pos]
  exact H

private theorem fiber_size {q : ℕ} {p : I → ℕ} (ha : Admissible q p)
    (h : SineRows q p) (k : I) (hm : minimalRow q p k) :
    3 ≤ (fiber q p (groupG q p k)).card := by
  have I1 := ds_info ha k
  have H := reduced_row ha h k hm
  by_contra! bad
  have max : (ds q p k).card ≤ 1 := by omega
  rcases eq_or_lt_of_le max with one|zero
  · obtain ⟨d,hd⟩ := card_eq_one.mp one
    have mem : d ∈ ds q p k := by rw [hd]; simp
    have v := I1.2 d mem
    rw [hd, sum_singleton] at H
    exact H.not_gt (one_entry_lt v.1 v.2)
  · have em : ds q p k = ∅ := card_eq_zero.mp (by omega)
    rw [em, sum_empty] at H
    norm_num at H

private theorem small_period_excludes {q : ℕ} {p : I → ℕ} (ha : Admissible q p) (k : I)
    (ht : q/groupG q p k ≤ 6) :
    (fiber q p (groupG q p k)).card ≤ 2 := by
  let g := groupG q p k
  let t := q/g
  let avail (u : ℕ) := (range 4).filter (fun v => 0<v ∧ 2*v ≤ u ∧ v.Coprime u)
  have hq : 0 < q := by have := ha.period; omega
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  calc
    _ ≤ (avail t).card := by
      apply card_le_card_of_injOn (fun i => mark q p i/g)
      · intro i hi
        have gi := (mem_filter.mp hi).2
        have H := reduced_mark_half ha i
        rw [gi] at H
        have eq : (mark q p i).gcd q = g := (gcd_mag (ha.bounds i).2).trans gi
        have di : g ∣ mark q p i := eq ▸ Nat.gcd_dvd_left _ _
        have mk : 0 < mark q p i := mag_pos (ha.bounds i).1 (ha.bounds i).2
        have aeq := Nat.mul_div_cancel' di
        have ap : 0 < mark q p i/g := by
          by_contra! hz
          rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at aeq
          omega
        have cop := Nat.coprime_div_gcd_div_gcd (m:=mark q p i) (n:=q) (eq.symm ▸ gp)
        rw [eq] at cop
        have HI : 2*(mark q p i/g) ≤ t := H
        have HT : t ≤ 6 := ht
        exact mem_filter.mpr ⟨mem_range.mpr (show mark q p i/g < 4 by omega),ap,H,cop⟩
      · intro i hi j hj e
        have di : g ∣ mark q p i := by simpa only [(mem_filter.mp hi).2] using group_dvd_mark ha i
        have dj : g ∣ mark q p j := by simpa only [(mem_filter.mp hj).2] using group_dvd_mark ha j
        apply mark_inj ha
        simpa only [Nat.mul_div_cancel' di,Nat.mul_div_cancel' dj] using congrArg (g*·) e
    _ ≤ 2 := by
      have L : t ≤ 6 := ht
      interval_cases t <;> decide

private theorem three_period {q : ℕ} {p : I → ℕ} (ha : Admissible q p)
    (h : SineRows q p) (k : I) (hm : minimalRow q p k)
    (hc : (fiber q p (groupG q p k)).card = 3) : q/groupG q p k = 7 := by
  have low : 6 < q/groupG q p k := by
    by_contra! bad
    have := small_period_excludes ha k bad
    omega
  by_contra ne
  have I1 := ds_info ha k
  have H := reduced_row ha h k hm
  have U := sorted_bound (ds q p k) (q/groupG q p k) 8 2 2 (by decide) (by omega)
    (by decide) (by omega) (by decide) I1.2
  have F : ∑ i ∈ range 2, sineEnvelope 8 (2+i) < 1 := by norm_num [sum_range_succ,sineEnvelope]
  exact (H.trans U).not_gt F

private theorem minimal_below {q : ℕ} {p : I → ℕ} (hq : 0 < q) (k : I) :
    ∃ i, minimalRow q p i ∧ groupG q p i ∣ groupG q p k := by
  classical
  let S := univ.filter (fun i => groupG q p i ∣ groupG q p k)
  obtain ⟨i,hi,low⟩ := exists_min_image S (groupG q p) (show S.Nonempty from
    ⟨k,mem_filter.mpr ⟨mem_univ _,dvd_refl _⟩⟩)
  have di := (mem_filter.mp hi).2
  refine ⟨i,?_,di⟩
  intro j hj
  exact le_antisymm (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq) hj)
    (low j (mem_filter.mpr ⟨mem_univ _,dvd_trans hj di⟩))

/-- In a primitive six-row system, at least one numerator is a unit. -/
theorem exists_unit {q : ℕ} {p : I → ℕ} (ha : Admissible q p) (h : SineRows q p) :
    ∃ i, (p i).Coprime q := by
  classical
  have hq : 0 < q := by have := ha.period; omega
  obtain ⟨i,mi,_⟩ := minimal_below (p:=p) hq 0
  by_contra! nu
  have ex : ∃ j, ¬ groupG q p i ∣ groupG q p j := by
    by_contra! allD
    have D : groupG q p i ∣ univ.gcd (groupG q p) := Finset.dvd_gcd_iff.mpr (fun j _ => allD j)
    have eq : univ.gcd (groupG q p) = 1 := ha.primitive
    rw [eq] at D
    exact nu i (Nat.dvd_one.mp D)
  obtain ⟨j,hj⟩ := ex
  obtain ⟨k,mk,dk⟩ := minimal_below (p:=p) hq j
  have ne : groupG q p i ≠ groupG q p k := fun e => hj (e.symm ▸ dk)
  let A := fiber q p (groupG q p i)
  let B := fiber q p (groupG q p k)
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x xa xb
    exact ne ((mem_filter.mp xa).2.symm.trans (mem_filter.mp xb).2)
  have ub : A.card+B.card ≤ 6 := by
    rw [← card_union_of_disjoint dis]
    simpa using card_le_univ (A ∪ B)
  have la : 3 ≤ A.card := fiber_size ha h i mi
  have lb : 3 ≤ B.card := fiber_size ha h k mk
  have pa := three_period ha h i mi (show A.card=3 by omega)
  have pb := three_period ha h k mk (show B.card=3 by omega)
  have qa : groupG q p i * 7 = q := by rw [← pa]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have qb : groupG q p k * 7 = q := by rw [← pb]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  exact ne (by omega)

private theorem unit_small_dist {q : ℕ} {p : I → ℕ} (ha : Admissible q p) (h : SineRows q p)
    (hq : 34 ≤ q) (k : I) (hk : (p k).Coprime q) :
    ∃ d ∈ ds q p k, d=2 ∨ (d=3 ∧ ∀ j, (p j).Coprime q) := by
  classical
  have kg : groupG q p k = 1 := hk
  have M : minimalRow q p k := by
    intro i hi
    rw [kg] at hi ⊢
    exact Nat.dvd_one.mp hi
  have facts := ds_info ha k
  have H := reduced_row ha h k M
  rw [kg,Nat.div_one] at H
  have bound (d) (hd : d ∈ ds q p k) : 2 ≤ d ∧ 2*d ≤ q := by
    simpa only [kg,Nat.div_one] using facts.2 d hd
  have card : (fiber q p (groupG q p k)).card ≤ 6 := by
    simpa using card_le_univ (fiber q p (groupG q p k))
  by_contra no
  have bad (d) (hd : d ∈ ds q p k) : ¬(d=2 ∨ (d=3 ∧ ∀ j, (p j).Coprime q)) :=
    fun hw => no ⟨d,hd,hw⟩
  by_cases allU : ∀ j, (p j).Coprime q
  · have lo (d) (hd : d ∈ ds q p k) : 4 ≤ d ∧ 2*d ≤ q := by
      have bb := bad d hd
      have B := bound d hd
      have h2 : d ≠ 2 := fun e => bb (Or.inl e)
      have : d ≠ 3 := fun e => bb (Or.inr ⟨e,allU⟩)
      exact ⟨by omega,B.2⟩
    have U := sorted_bound (ds q p k) q 34 4 5 (by decide) hq (by decide)
      (by omega) (by decide) lo
    have F : ∑ i ∈ range 5, sineEnvelope 34 (4+i) < 1 := by norm_num [sum_range_succ,sineEnvelope]
    exact (H.trans U).not_gt F
  · have less : (fiber q p (groupG q p k)).card < 6 := by
      by_contra! big
      have eq : fiber q p (groupG q p k) = univ := eq_of_subset_of_card_le
        (subset_univ _) (by simpa using big)
      apply allU
      intro j
      have mem : j ∈ fiber q p (groupG q p k) := eq.symm ▸ mem_univ _
      exact (mem_filter.mp mem).2.trans kg
    have lo (d) (hd : d ∈ ds q p k) : 3 ≤ d ∧ 2*d ≤ q := by
      have B := bound d hd
      have ne : d ≠ 2 := fun e => bad d hd (Or.inl e)
      exact ⟨by omega,B.2⟩
    have U := sorted_bound (ds q p k) q 34 3 4 (by decide) hq (by decide)
      (by omega) (by decide) lo
    have F : ∑ i ∈ range 4, sineEnvelope 34 (3+i) < 1 := by norm_num [sum_range_succ,sineEnvelope]
    exact (H.trans U).not_gt F

/-- Every unit has a small-ratio unit neighbor. A three-edge is needed only
when all six numerators are units. -/
theorem small_neighbor {q : ℕ} {p : I → ℕ} (ha : Admissible q p) (h : SineRows q p)
    (hq : 34 ≤ q) (k : I) (hk : (p k).Coprime q) :
    ∃ i : I, i ≠ k ∧ (p i).Coprime q ∧ ∃ d : ℕ,
      (d = 2 ∨ (d = 3 ∧ ∀ j, (p j).Coprime q)) ∧
        magnitude q (d * magnitude q (p i)) = magnitude q (p k) := by
  obtain ⟨d,hd,hw⟩ := unit_small_dist ha h hq k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  have hh := mem_erase.mp hi
  have gi := (mem_filter.mp hh.2).2
  have kg : groupG q p k = 1 := hk
  have move (t : ℕ) (et : t=q) (B D A : ℕ)
      (hs : (B:ZMod t)*D = A ∨ (B:ZMod t)*D = -A) :
      (B:ZMod q)*D = A ∨ (B:ZMod q)*D = -A := by subst t; exact hs
  have H := move (q/groupG q p k) (by rw [kg,Nat.div_one]) (mark q p i/groupG q p k)
    (redDist q p k i) (mark q p k/groupG q p k) (red_facts ha k i gi).2.2
  simp only [kg,Nat.div_one] at H
  refine ⟨i,hh.1,gi.trans kg,_,hw,?_⟩
  have HH : ((redDist q p k i * mark q p i : ℕ):ZMod q) = mark q p k ∨
      ((redDist q p k i * mark q p i : ℕ):ZMod q) = -(mark q p k : ZMod q) := by
    rw [Nat.cast_mul, mul_comm]
    exact H
  exact (mag_of_sign (by omega) HH).trans (mag_fix (by omega) (mag_half _ _))

#print axioms sine_ratio_upper
#print axioms grid_rows
#print axioms exists_unit
#print axioms small_neighbor

end FraenkelSixSet.General

namespace FraenkelSixSet.General

open Finset Function
open scoped BigOperators

private def pathProduct {A : Type*} (f : A → A) (d : A → ℕ) : ℕ → A → ℕ
  | 0, _ => 1
  | n+1, u => d u * pathProduct f d n (f u)

private theorem path_bound {A : Type*} (f : A → A) (d : A → ℕ) (hd : ∀ v, 2 ≤ d v ∧ d v ≤ 3)
    (n : ℕ) (u : A) : 2^n ≤ pathProduct f d n u ∧ pathProduct f d n u ≤ 3^n := by
  induction n generalizing u with
  | zero => simp [pathProduct]
  | succ n ih =>
    simp only [pathProduct, pow_succ']
    exact ⟨Nat.mul_le_mul (hd u).1 (ih (f u)).1, Nat.mul_le_mul (hd u).2 (ih (f u)).2⟩

private theorem path_two {A : Type*} (f : A → A) (d : A → ℕ) (hd : ∀ v, d v = 2) (n : ℕ) (u : A) :
    pathProduct f d n u = 2^n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp only [pathProduct, hd, ih, pow_succ']

private theorem path_factors {A : Type*} (f : A → A) (d : A → ℕ) (hd : ∀ v, d v = 2 ∨ d v = 3)
    (n : ℕ) (u : A) : ∃ a b : ℕ, a+b=n ∧ pathProduct f d n u = 2^a*3^b := by
  induction n generalizing u with
  | zero => exact ⟨0,0,rfl,by rfl⟩
  | succ n ih =>
    obtain ⟨a,b,ab,h⟩ := ih (f u)
    rcases hd u with h₂|h₃
    · exact ⟨a+1,b,by omega,by simp only [pathProduct,h₂,h,pow_succ']; ring⟩
    · refine ⟨a,b+1,by omega,?_⟩
      rw [pathProduct,h₃,h,pow_succ']; ring

private def graphSigned {q : ℕ} (a b : ZMod q) := a=b ∨ a= -b

private theorem signed_path {A : Type*} {q : ℕ} (f : A → A) (d : A → ℕ) (v : A → ZMod q)
    (he : ∀ u, graphSigned (v u) ((d u : ZMod q)*v (f u))) (n : ℕ) (u : A) :
    graphSigned (v u) ((pathProduct f d n u : ZMod q)*v (f^[n] u)) := by
  induction n generalizing u with
  | zero => simp [graphSigned,pathProduct]
  | succ n ih =>
    rw [pathProduct, Nat.cast_mul, iterate_succ_apply]
    rcases he u with a|a <;> rcases ih (f u) with b|b
    · left; rw [a,b]; ring
    · right; rw [a,b]; ring
    · right; rw [a,b]; ring
    · left; rw [a,b]; ring

private theorem cycle_divisor {A : Type*} {q : ℕ} (f : A → A) (d : A → ℕ) (v : A → ZMod q)
    (hu : ∀ u, IsUnit (v u)) (he : ∀ u, graphSigned (v u) ((d u : ZMod q)*v (f u)))
    (hd : ∀ u, 2 ≤ d u ∧ d u ≤ 3) (n : ℕ) (hn : 0 < n) (u : A) (cycle : f^[n] u = u) :
    let D := pathProduct f d n u
    (q ∣ D-1 ∨ q ∣ D+1) ∧ q ≤ D+1 := by
  let D := pathProduct f d n u
  have hb : 2 ≤ D := (show 2^1 ≤ 2^n from Nat.pow_le_pow_right (by decide) hn).trans (path_bound f d hd n u).1
  have sig := signed_path f d v he n u
  rw [cycle] at sig
  have divis : q ∣ D-1 ∨ q ∣ D+1 := by
    rcases sig with e|e
    · have z : (D : ZMod q) = 1 := (hu u).mul_right_cancel (by simpa [D] using e.symm)
      left
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega : 1 ≤ D), z]; simp
    · have z : (D : ZMod q) = -1 := (hu u).mul_right_cancel (by simpa [D] using (congrArg Neg.neg e).symm)
      right
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add, z]; simp
  refine ⟨divis, ?_⟩
  rcases divis with h|h
  · have := Nat.le_of_dvd (by omega : 0 < D-1) h; omega
  · exact Nat.le_of_dvd (by omega) h

private theorem iterate_collision {A : Type*} (f : A → A) (u : A) {i j : ℕ} (h : i < j)
    (eqn : f^[i] u = f^[j] u) : f^[j-i] (f^[i] u) = f^[i] u := by
  rw [← iterate_add_apply, show j-i+i=j by omega, ← eqn]

/-- A proper subset must have a crossing edge if the first four iterates of
any vertex are distinct. Otherwise both parts would contain four vertices. -/
private theorem graph_cross (f : I → I) (z : I → ℕ) {q : ℕ}
    (edge : ∀ i, Neighbor q (z i) (z (f i)))
    (short : ∀ x, Function.Injective (fun n : Fin 4 => f^[n.val] x))
    (S : Finset I) (hs : S.Nonempty) (hn : S ≠ univ) :
    ∃ i ∈ S, ∃ j ∉ S, Neighbor q (z j) (z i) := by
  classical
  have symm {a b : ℕ} (h : Neighbor q a b) : Neighbor q b a := by
    obtain ⟨m,hm,hc,hp⟩ := h
    exact ⟨m,hm,hc,hp.symm⟩
  by_contra! no
  have stable (x : I) : f x ∈ S ↔ x ∈ S := by
    constructor
    · intro hx
      by_contra out
      exact no (f x) hx x out (edge x)
    · intro hx
      by_contra out
      exact no x hx (f x) out (symm (edge x))
  have stays (x : I) (n : ℕ) : f^[n] x ∈ S ↔ x ∈ S := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',stable,ih]
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ : ∃ b : I, b ∉ S := by
    by_contra! all
    exact hn (Finset.eq_univ_of_forall all)
  let g : Fin 4 ⊕ Fin 4 → I := Sum.elim (fun n => f^[n.val] a) (fun n => f^[n.val] b)
  have inj : Function.Injective g := by
    rintro (i|i) (j|j) eqn
    · exact congrArg Sum.inl (short a eqn)
    · have x := (stays a i.val).2 ha
      change f^[i.val] a = f^[j.val] b at eqn
      exact (hb ((stays b j.val).1 (eqn ▸ x))).elim
    · have x := (stays a j.val).2 ha
      change f^[i.val] b = f^[j.val] a at eqn
      exact (hb ((stays b i.val).1 (eqn.symm ▸ x))).elim
    · exact congrArg Sum.inr (short b eqn)
  have impossible := Fintype.card_le_of_injective g inj
  norm_num [I] at impossible

private theorem graph_grows (z : I → ℕ) (hz : Function.Injective z) {q : ℕ} (one : ∃ i, z i = 1)
    (cross : ∀ S : Finset I, S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, Neighbor q (z j) (z i)) :
    ∃ s, Grows q s ∧ s.Perm (List.ofFn z) := by
  classical
  obtain ⟨u,hu⟩ := one
  have build (k : ℕ) (h : k < 6) : ∃ l : List I, l.Nodup ∧ l.length=k+1 ∧ Grows q (l.map z) := by
    induction k with
    | zero => exact ⟨[u],by simp,rfl,by simpa [hu] using (Grows.root : Grows q [1])⟩
    | succ k ih =>
      obtain ⟨l,nd,len,g⟩ := ih (by omega)
      have card := List.toFinset_card_of_nodup nd
      have someElem : l.toFinset.Nonempty := Finset.card_pos.mp (by omega)
      have proper : l.toFinset ≠ univ := by
        intro un; rw [un] at card; simp [I] at card; omega
      obtain ⟨i,hi,j,hj,he⟩ := cross l.toFinset someElem proper
      have inL : i ∈ l := by simpa using hi
      have outL : j ∉ l := by simpa using hj
      refine ⟨j::l,List.nodup_cons.mpr ⟨outL,nd⟩,by simp [len],?_⟩
      apply Grows.step g
      · rintro hh
        obtain ⟨b,hb,eqn⟩ := List.mem_map.mp hh
        exact outL (hz eqn ▸ hb)
      · exact ⟨z i, List.mem_map_of_mem inL, he⟩
  obtain ⟨l,nd,len,g⟩ := build 5 (by decide)
  have all : l.toFinset = univ := Finset.eq_univ_of_card _ (by simp [List.toFinset_card_of_nodup nd,len,I])
  have perm : l.Perm (List.finRange 6) := List.perm_ext_iff_of_nodup nd (List.nodup_finRange 6) |>.mpr (by
    intro x
    have hh : x ∈ l.toFinset := by rw [all]; exact Finset.mem_univ x
    exact ⟨fun _ => List.mem_finRange _, fun _ => List.mem_toFinset.mp hh⟩)
  exact ⟨l.map z,g,by rw [List.ofFn_eq_map]; exact perm.map z⟩

/-- At most six signed ratios constrain the modulus. Four consecutive
vertices are distinct at large moduli, so two components cannot fit. -/
theorem range_and_growth {q : ℕ} {p : I → ℕ} (ha : Admissible q p) (h : SineRows q p)
    (h1 : ∃ i, p i = 1) : RangeAndGrowth q p := by
  classical
  by_cases small : q ≤ 33
  · exact Or.inl small
  right
  have hq : 34 ≤ q := by omega
  have pos : 0 < q := by omega
  let _ : NeZero q := ⟨by omega⟩
  let U := {i : I // (p i).Coprime q}
  let z (i : I) := magnitude q (p i)
  have available (u : U) : ∃ v : U, ∃ d : ℕ, (d=2 ∨ (d=3 ∧ ∀ j, (p j).Coprime q)) ∧
      magnitude q (d*z v.val) = z u.val := by
    obtain ⟨i,_,hi,d,hd,he⟩ := small_neighbor ha h hq u.val u.property
    exact ⟨⟨i,hi⟩, d, hd, he⟩
  choose f d hd he using available
  let v (u : U) : ZMod q := z u.val
  have units (u : U) : IsUnit (v u) := by
    apply (ZMod.isUnit_iff_coprime _ _).2
    change (magnitude q (p u.val)).gcd q = 1
    rw [gcd_mag (ha.bounds _).2]
    exact u.property
  have bounds (u : U) : 2 ≤ d u ∧ d u ≤ 3 := by rcases hd u with hh|⟨hh,_⟩ <;> omega
  have signed (u : U) : graphSigned (v u) ((d u : ZMod q)*v (f u)) := by
    change graphSigned ((z u.val : ℕ) : ZMod q) ((d u : ZMod q)*(z (f u).val : ZMod q))
    rw [← he u]
    simpa [graphSigned] using mag_sign (a := d u * z (f u).val) pos
  obtain ⟨a,ha1⟩ := h1
  let start : U := ⟨a,by simp [ha1]⟩
  have allUnits : ∀ j, (p j).Coprime q := by
    by_contra missing
    have two (u : U) : d u = 2 := (hd u).resolve_right (fun hj => missing hj.2)
    let walk (n : I) : I := (f^[n.val] start).val
    have inj : Function.Injective walk := by
      have impossible {i j : I} (hlt : i < j) (hh : walk i = walk j) : False := by
        have cy := iterate_collision f start (show i.val < j.val from hlt) (Subtype.ext hh)
        have bd := (cycle_divisor f d v units signed bounds (j.val-i.val) (Nat.sub_pos_of_lt hlt) _ cy).2
        rw [path_two f d two] at bd
        have powle : 2^(j.val-i.val) ≤ 2^5 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      intro i j hh
      rcases lt_trichotomy i j with lt|eq|gt
      · exact (impossible lt hh).elim
      · exact eq
      · exact (impossible gt hh.symm).elim
    apply missing
    intro j
    obtain ⟨n,rfl⟩ := Finite.surjective_of_injective inj j
    exact (f^[n.val] start).property
  let lift (i : I) : U := ⟨i,allUnits i⟩
  let F (i : I) := (f (lift i)).val
  let D (i : I) := d (lift i)
  let V (i : I) : ZMod q := z i
  have hs (i : I) : graphSigned (V i) ((D i : ZMod q)*V (F i)) := signed (lift i)
  have hu (i : I) : IsUnit (V i) := units (lift i)
  have hb (i : I) : 2 ≤ D i ∧ D i ≤ 3 := bounds (lift i)
  have hfac (i : I) : D i = 2 ∨ D i = 3 := (hd (lift i)).imp_right And.left
  have collision {i j : Fin 7} (lt : i < j) (eqn : F^[i.val] a = F^[j.val] a) : q ≤ 730 ∧ CycleModulus q := by
    have cy := iterate_collision F a (show i.val < j.val from lt) eqn
    have len : 0 < j.val-i.val := by omega
    obtain ⟨divis,bd⟩ := cycle_divisor F D V hu hs hb _ len _ cy
    have upper := (path_bound F D hb (j.val-i.val) (F^[i.val] a)).2
    have powle : 3^(j.val-i.val) ≤ 3^6 := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨x,y,l,fac⟩ := path_factors F D hfac (j.val-i.val) (F^[i.val] a)
    exact ⟨by omega, x,y, by omega, by omega, by simpa only [fac] using divis⟩
  obtain ⟨i,j,ne,eqn⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun n : Fin 7 => F^[n.val] a) (by decide)
  obtain ⟨upper,cy⟩ : q ≤ 730 ∧ CycleModulus q := (lt_or_gt_of_ne ne).elim
    (fun lt => collision lt eqn) (fun gt => collision gt eqn.symm)
  refine ⟨upper,cy,?_⟩
  have short (x : I) : Function.Injective (fun n : Fin 4 => F^[n.val] x) := by
    have impossible {i j : Fin 4} (lt : i < j) (eqn : F^[i.val] x = F^[j.val] x) : False := by
      have cy := iterate_collision F x (show i.val < j.val from lt) eqn
      have bd := (cycle_divisor F D V hu hs hb (j.val-i.val) (Nat.sub_pos_of_lt lt) _ cy).2
      have upper := (path_bound F D hb (j.val-i.val) (F^[i.val] x)).2
      have powle : 3^(j.val-i.val) ≤ 3^3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    intro i j eqn
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (impossible lt eqn).elim
    · exact eq
    · exact (impossible gt eqn.symm).elim
  have neighbor (i : I) : Neighbor q (z i) (z (F i)) := by
    have prod : IsUnit ((D i : ZMod q)*V (F i)) := by
      rcases hs i with hh|hh
      · rw [← hh]; exact hu i
      · simpa [hh] using (hu i).neg
    refine ⟨D i,hfac i,(ZMod.isUnit_iff_coprime _ _).1 (isUnit_of_mul_isUnit_left prod),Or.inr ?_⟩
    exact he (lift i)
  apply graph_grows z (mark_inj ha) _ (graph_cross F z neighbor short)
  exact ⟨a,by dsimp [z]; rw [ha1]; unfold magnitude; simp [Nat.mod_eq_of_lt (by omega : 1 < q)]; omega⟩

#print axioms range_and_growth

end FraenkelSixSet.General

namespace FraenkelSixSet.General

/-- Multiplication by two or three, and the inverse multiplications, give
all neighbors among unsigned unit classes. -/
def growthOptions (q y : ℕ) : List ℕ := [2,3].flatMap (fun h : ℕ =>
  if h.Coprime q then [magnitude q (h*y), magnitude q (((h : ZMod q)⁻¹).val*y)] else [])

theorem mem_growthOptions {q x y : ℕ} (pos : 0 < q) (hx : 2*x ≤ q) (edge : Neighbor q x y) :
    x ∈ growthOptions q y := by
  let _ : NeZero q := ⟨pos.ne'⟩
  obtain ⟨h,choice,hc,direct⟩ := edge
  apply List.mem_flatMap.mpr
  refine ⟨h, by simpa using choice, ?_⟩
  rw [ite_eq_left hc]
  rcases direct with forward|backward
  · have sy : (y : ZMod q) = (h : ZMod q)*x ∨ (y : ZMod q) = -((h : ZMod q)*x) := by
      simpa only [forward,Nat.cast_mul] using mag_sign (a := h*x) pos
    have unit := (ZMod.isUnit_iff_coprime h q).2 hc
    have inv := ZMod.inv_mul_of_unit (h : ZMod q) unit
    have sign : ((((h : ZMod q)⁻¹).val*y : ℕ) : ZMod q) = x ∨
        ((((h : ZMod q)⁻¹).val*y : ℕ) : ZMod q) = -x := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      rcases sy with e|e
      · left; rw [e, ← mul_assoc, inv, one_mul]
      · right; rw [e, mul_neg, ← mul_assoc, inv, one_mul]
    have eqn := (mag_of_sign pos sign).trans (mag_fix pos hx)
    simp [eqn]
  · simp [backward]

end FraenkelSixSet.General

namespace FraenkelSixSet.General
namespace Phase

open Finset
open scoped BigOperators

def modulus (q : ℕ) := (5^q-1)/4

abbrev R (q : ℕ) := ZMod (modulus q)

private def weight (q : ℕ) (x : ZMod q) : R q := 5^x.val

def coeff (q a : ℕ) : R q :=
  ((List.range q).map (fun x : ℕ => (indicator q a 0 (x : ZMod q) : R q) * 5^x)).sum

def hashes (q a b c : ℕ) (negative : Bool) : List ℕ :=
  let A := coeff q a
  let B := coeff q b
  let C := coeff q c
  (List.range q).flatMap (fun u => (List.range q).map (fun v =>
    let x : R q := A + B*5^u + C*5^v
    ((if negative then -x else x)^q).val))

/-- The triples lie in disjoint sets of qth powers after factoring out their
first phases. The common modulus is the sum of all q powers of five. -/
def reject (q : ℕ) : List ℕ → Bool
  | [a,b,c,d,e,f] =>
    (q == 17 || q == 19 || q == 23) &&
      (hashes q a b c false).all (fun x =>
        !((Std.TreeSet.ofList (hashes q d e f true) compare).contains x))
  | _ => false

private def good (q : ℕ) : Prop := q = 17 ∨ q = 19 ∨ q = 23

private theorem weight_mul {q : ℕ} (hq : good q) (a b : ZMod q) :
    weight q (a+b) = weight q a * weight q b := by
  rcases hq with rfl|rfl|rfl
  · exact (by decide +kernel : ∀ a b : ZMod 17, weight 17 (a+b) = weight 17 a * weight 17 b) a b
  · exact (by decide +kernel : ∀ a b : ZMod 19, weight 19 (a+b) = weight 19 a * weight 19 b) a b
  · exact (by decide +kernel : ∀ a b : ZMod 23, weight 23 (a+b) = weight 23 a * weight 23 b) a b

private theorem weight_pow {q : ℕ} (hq : good q) (a : ZMod q) : (weight q a)^q = 1 := by
  rcases hq with rfl|rfl|rfl
  · exact (by decide +kernel : ∀ a : ZMod 17, (weight 17 a)^17 = 1) a
  · exact (by decide +kernel : ∀ a : ZMod 19, (weight 19 a)^19 = 1) a
  · exact (by decide +kernel : ∀ a : ZMod 23, (weight 23 a)^23 = 1) a

private theorem sum_17 : ∑ x : ZMod 17, weight 17 x = 0 := by decide +kernel
private theorem coeff_17 : ∀ j : Fin 17, coeff 17 j.val =
    ∑ x : ZMod 17, (indicator 17 j.val 0 x : R 17) * weight 17 x := by decide +kernel

private theorem sum_19 : ∑ x : ZMod 19, weight 19 x = 0 := by decide +kernel
private theorem coeff_19 : ∀ j : Fin 19, coeff 19 j.val =
    ∑ x : ZMod 19, (indicator 19 j.val 0 x : R 19) * weight 19 x := by decide +kernel

private theorem sum_23 : ∑ x : ZMod 23, weight 23 x = 0 := by decide +kernel
private theorem coeff_23 : ∀ j : Fin 23, coeff 23 j.val =
    ∑ x : ZMod 23, (indicator 23 j.val 0 x : R 23) * weight 23 x := by decide +kernel

private theorem weight_sum {q : ℕ} [NeZero q] (hq : good q) : ∑ x : ZMod q, weight q x = 0 := by
  rcases hq with rfl|rfl|rfl
  · exact sum_17
  · exact sum_19
  · exact sum_23

private theorem coeff_fin {q : ℕ} [NeZero q] (hq : good q) (a : ℕ) (ha : a < q) :
    coeff q a = ∑ x : ZMod q, (indicator q a 0 x : R q) * weight q x := by
  rcases hq with rfl|rfl|rfl
  · exact coeff_17 ⟨a,ha⟩
  · exact coeff_19 ⟨a,ha⟩
  · exact coeff_23 ⟨a,ha⟩

private theorem shifted {q : ℕ} [NeZero q] (hq : good q) (a : ℕ) (ha : a < q) (r : ZMod q) :
    coeff q a * weight q r = ∑ x : ZMod q, (indicator q a r x : R q)*weight q x := by
  rw [coeff_fin hq a ha, sum_mul]
  have step (x : ZMod q) :
      (indicator q a 0 x : R q) * weight q x * weight q r =
        (indicator q a r (x+r) : R q) * weight q (x+r) := by
    simp [indicator,saw,weight_mul hq]
  simp_rw [step]
  exact Fintype.sum_equiv (Equiv.addRight r) _ _ (fun _ => rfl)

private theorem total_zero {q : ℕ} {p : I → ℕ} {r : I → ZMod q} (ha : Admissible q p)
    (hc : Covered q p r) (hq : good q) :
    ∑ i, coeff q (p i) * weight q (r i) = 0 := by
  have : NeZero q := ⟨by have := ha.period; omega⟩
  obtain ⟨c,hc⟩ := hc
  simp_rw [fun i => shifted hq (p i) (ha.bounds i).2 (r i)]
  rw [sum_comm]
  simp_rw [← sum_mul]
  have cast (x : ZMod q) : ∑ i, (indicator q (p i) (r i) x : R q) = c := by
    rw [← Nat.cast_sum, hc x]
  simp_rw [cast]
  rw [← mul_sum,weight_sum hq,mul_zero]

private def normalized (q a b c : ℕ) (u v : ZMod q) : R q :=
  coeff q a + coeff q b * weight q u + coeff q c * weight q v

private theorem mem_hash {q : ℕ} [NeZero q] (a b c : ℕ) (u v : ZMod q) (neg : Bool) :
    ((if neg then -normalized q a b c u v else normalized q a b c u v)^q).val ∈
      hashes q a b c neg :=
  List.mem_flatMap.mpr ⟨u.val,List.mem_range.mpr (ZMod.val_lt _),
    List.mem_map.mpr ⟨v.val,List.mem_range.mpr (ZMod.val_lt _),rfl⟩⟩

private theorem triple_factor {q : ℕ} (hq : good q) (a b c : ℕ) (r s t : ZMod q) :
    coeff q a * weight q r + coeff q b * weight q s + coeff q c * weight q t =
      weight q r * normalized q a b c (s-r) (t-r) := by
  have es : weight q s = weight q (s-r) * weight q r := by
    simpa using weight_mul hq (s-r) r
  have et : weight q t = weight q (t-r) * weight q r := by
    simpa using weight_mul hq (t-r) r
  unfold normalized
  linear_combination coeff q b * es + coeff q c * et

private theorem reject_six {q : ℕ} {p : I → ℕ} {r : I → ZMod q}
    (ha : Admissible q p) (hc : Covered q p r) (a b c d e f : ℕ)
    (perm : (List.ofFn p).Perm [a,b,c,d,e,f]) (rej : reject q [a,b,c,d,e,f] = true) : False := by
  classical
  have : NeZero q := ⟨by have := ha.period; omega⟩
  obtain ⟨hg,hchecks⟩ := Bool.and_eq_true_iff.mp rej
  have hq : good q := by simpa [good,or_assoc] using hg
  let phase (v : ℕ) := if h : ∃ i, p i = v then r h.choose else 0
  have atrow (i : I) : phase (p i) = r i := by
    have H : ∃ j, p j = p i := ⟨i,rfl⟩
    simp only [phase, dite_eq_left H, ha.distinct H.choose_spec]
  let V (v : ℕ) := coeff q v * weight q (phase v)
  have sum0 : ((List.ofFn p).map V).sum = 0 := by
    rw [List.map_ofFn,List.sum_ofFn]
    simpa only [Function.comp_apply,V,atrow] using total_zero ha hc hq
  have H := (perm.map V).sum_eq.symm.trans sum0
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at H
  let X := normalized q a b c (phase b-phase a) (phase c-phase a)
  let Y := normalized q d e f (phase e-phase d) (phase f-phase d)
  have px := triple_factor hq a b c (phase a) (phase b) (phase c)
  have py := triple_factor hq d e f (phase d) (phase e) (phase f)
  have E : weight q (phase a) * X = weight q (phase d) * (-Y) := by
    dsimp only [V] at H
    dsimp only [X,Y]
    linear_combination H - px - py
  have eqn : X^q = (-Y)^q := by
    have he := congrArg (fun z : R q => z^q) E
    simpa only [mul_pow,weight_pow hq,one_mul] using he
  have l : (X^q).val ∈ hashes q a b c false := mem_hash a b c _ _ false
  have rt : ((-Y)^q).val ∈ hashes q d e f true := mem_hash d e f _ _ true
  have contra := List.all_eq_true.mp hchecks (X^q).val l
  rw [eqn] at contra
  exact (show ((-Y)^q).val ∉ hashes q d e f true by simpa using contra) rt

/-- The modular triple obstruction contradicts an actual perfect cover. -/
theorem impossible {q : ℕ} {p : I → ℕ} {r : I → ZMod q} (ha : Admissible q p)
    (hc : Covered q p r) (s : List ℕ) (perm : (List.ofFn p).Perm s) (rej : reject q s = true) : False := by
  rcases s with _|⟨a,s⟩ <;> try contradiction
  rcases s with _|⟨b,s⟩ <;> try contradiction
  rcases s with _|⟨c,s⟩ <;> try contradiction
  rcases s with _|⟨d,s⟩ <;> try contradiction
  rcases s with _|⟨e,s⟩ <;> try contradiction
  rcases s with _|⟨f,s⟩ <;> try contradiction
  rcases s with _|⟨_,_⟩
  · exact reject_six ha hc a b c d e f perm rej
  · contradiction

/-- The signed supports excluded by the modular phase test. -/
def excluded : ℕ → List (List ℕ)
  | 17 => [[1,15,3,4,5,6],
      [1,15,3,12,11,9],
      [1,15,14,6,7,8],
      [1,2,13,5,6,7],
      [1,14,13,5,10,8],
      [1,3,4,11,7,8]]
  | 19 => [[1,17,16,15,14,13],
      [1,17,3,4,5,8],
      [1,17,3,4,6,7],
      [1,17,3,14,13,9],
      [1,17,3,14,12,10],
      [1,17,3,13,12,11],
      [1,17,16,6,7,10],
      [1,17,16,6,8,9],
      [1,2,3,12,11,9],
      [1,2,15,14,13,12],
      [1,2,15,5,6,9],
      [1,2,15,5,7,8],
      [1,17,4,13,12,10],
      [1,17,15,7,8,9],
      [1,2,14,6,7,8],
      [1,16,15,5,12,8],
      [1,16,15,5,11,9],
      [1,16,4,13,12,11],
      [1,3,4,13,7,10],
      [1,3,4,13,8,9],
      [1,16,14,6,11,9],
      [1,3,5,12,8,9],
      [1,15,14,6,11,10],
      [1,14,13,12,8,9]]
  | 23 => [[1,21,3,4,6,11],
      [1,21,3,4,8,9],
      [1,21,20,18,17,15],
      [1,21,20,6,10,11],
      [1,21,4,17,15,11],
      [1,2,19,7,8,9],
      [1,21,4,16,15,12],
      [1,21,19,7,10,11],
      [1,2,18,17,16,15],
      [1,2,18,6,8,11],
      [1,20,19,5,15,9],
      [1,3,4,17,9,12],
      [1,20,19,8,9,12],
      [1,3,4,14,13,11],
      [1,20,18,6,15,9],
      [1,3,18,6,8,10],
      [1,20,18,6,13,11],
      [1,3,18,7,8,9]]
  | _ => []

private theorem phase_17_1 : reject 17 [1,15,3,4,5,6] = true := by decide +kernel
private theorem phase_17_2 : reject 17 [1,15,3,12,11,9] = true := by decide +kernel
private theorem phase_17_3 : reject 17 [1,15,14,6,7,8] = true := by decide +kernel
private theorem phase_17_4 : reject 17 [1,2,13,5,6,7] = true := by decide +kernel
private theorem phase_17_5 : reject 17 [1,14,13,5,10,8] = true := by decide +kernel
private theorem phase_17_6 : reject 17 [1,3,4,11,7,8] = true := by decide +kernel
private theorem phase_19_1 : reject 19 [1,17,16,15,14,13] = true := by decide +kernel
private theorem phase_19_2 : reject 19 [1,17,3,4,5,8] = true := by decide +kernel
private theorem phase_19_3 : reject 19 [1,17,3,4,6,7] = true := by decide +kernel
private theorem phase_19_4 : reject 19 [1,17,3,14,13,9] = true := by decide +kernel
private theorem phase_19_5 : reject 19 [1,17,3,14,12,10] = true := by decide +kernel
private theorem phase_19_6 : reject 19 [1,17,3,13,12,11] = true := by decide +kernel
private theorem phase_19_7 : reject 19 [1,17,16,6,7,10] = true := by decide +kernel
private theorem phase_19_8 : reject 19 [1,17,16,6,8,9] = true := by decide +kernel
private theorem phase_19_9 : reject 19 [1,2,3,12,11,9] = true := by decide +kernel
private theorem phase_19_10 : reject 19 [1,2,15,14,13,12] = true := by decide +kernel
private theorem phase_19_11 : reject 19 [1,2,15,5,6,9] = true := by decide +kernel
private theorem phase_19_12 : reject 19 [1,2,15,5,7,8] = true := by decide +kernel
private theorem phase_19_13 : reject 19 [1,17,4,13,12,10] = true := by decide +kernel
private theorem phase_19_14 : reject 19 [1,17,15,7,8,9] = true := by decide +kernel
private theorem phase_19_15 : reject 19 [1,2,14,6,7,8] = true := by decide +kernel
private theorem phase_19_16 : reject 19 [1,16,15,5,12,8] = true := by decide +kernel
private theorem phase_19_17 : reject 19 [1,16,15,5,11,9] = true := by decide +kernel
private theorem phase_19_18 : reject 19 [1,16,4,13,12,11] = true := by decide +kernel
private theorem phase_19_19 : reject 19 [1,3,4,13,7,10] = true := by decide +kernel
private theorem phase_19_20 : reject 19 [1,3,4,13,8,9] = true := by decide +kernel
private theorem phase_19_21 : reject 19 [1,16,14,6,11,9] = true := by decide +kernel
private theorem phase_19_22 : reject 19 [1,3,5,12,8,9] = true := by decide +kernel
private theorem phase_19_23 : reject 19 [1,15,14,6,11,10] = true := by decide +kernel
private theorem phase_19_24 : reject 19 [1,14,13,12,8,9] = true := by decide +kernel
private theorem phase_23_1 : reject 23 [1,21,3,4,6,11] = true := by decide +kernel
private theorem phase_23_2 : reject 23 [1,21,3,4,8,9] = true := by decide +kernel
private theorem phase_23_3 : reject 23 [1,21,20,18,17,15] = true := by decide +kernel
private theorem phase_23_4 : reject 23 [1,21,20,6,10,11] = true := by decide +kernel
private theorem phase_23_5 : reject 23 [1,21,4,17,15,11] = true := by decide +kernel
private theorem phase_23_6 : reject 23 [1,2,19,7,8,9] = true := by decide +kernel
private theorem phase_23_7 : reject 23 [1,21,4,16,15,12] = true := by decide +kernel
private theorem phase_23_8 : reject 23 [1,21,19,7,10,11] = true := by decide +kernel
private theorem phase_23_9 : reject 23 [1,2,18,17,16,15] = true := by decide +kernel
private theorem phase_23_10 : reject 23 [1,2,18,6,8,11] = true := by decide +kernel
private theorem phase_23_11 : reject 23 [1,20,19,5,15,9] = true := by decide +kernel
private theorem phase_23_12 : reject 23 [1,3,4,17,9,12] = true := by decide +kernel
private theorem phase_23_13 : reject 23 [1,20,19,8,9,12] = true := by decide +kernel
private theorem phase_23_14 : reject 23 [1,3,4,14,13,11] = true := by decide +kernel
private theorem phase_23_15 : reject 23 [1,20,18,6,15,9] = true := by decide +kernel
private theorem phase_23_16 : reject 23 [1,3,18,6,8,10] = true := by decide +kernel
private theorem phase_23_17 : reject 23 [1,20,18,6,13,11] = true := by decide +kernel
private theorem phase_23_18 : reject 23 [1,3,18,7,8,9] = true := by decide +kernel

private theorem all_17 : (excluded 17).all (reject 17) = true := by
  simp only [excluded, List.all_cons, List.all_nil, Bool.true_and,
    phase_17_1, phase_17_2, phase_17_3, phase_17_4, phase_17_5, phase_17_6]

private theorem all_19 : (excluded 19).all (reject 19) = true := by
  simp only [excluded, List.all_cons, List.all_nil, Bool.true_and,
    phase_19_1, phase_19_2, phase_19_3, phase_19_4, phase_19_5, phase_19_6, phase_19_7, phase_19_8, phase_19_9, phase_19_10, phase_19_11, phase_19_12, phase_19_13, phase_19_14, phase_19_15, phase_19_16, phase_19_17, phase_19_18, phase_19_19, phase_19_20, phase_19_21, phase_19_22, phase_19_23, phase_19_24]

private theorem all_23 : (excluded 23).all (reject 23) = true := by
  simp only [excluded, List.all_cons, List.all_nil, Bool.true_and,
    phase_23_1, phase_23_2, phase_23_3, phase_23_4, phase_23_5, phase_23_6, phase_23_7, phase_23_8, phase_23_9, phase_23_10, phase_23_11, phase_23_12, phase_23_13, phase_23_14, phase_23_15, phase_23_16, phase_23_17, phase_23_18]

/-- Every listed survivor fails the modular phase test, for every choice of shifts. -/
theorem excluded_reject {q : ℕ} {s : List ℕ} (hs : s ∈ excluded q) : reject q s = true := by
  have all : (excluded q).all (reject q) = true := by
    by_cases h : q = 17
    · subst q; exact all_17
    by_cases h' : q = 19
    · subst q; exact all_19
    by_cases h'' : q = 23
    · subst q; exact all_23
    unfold excluded
    split <;> simp_all
  exact List.all_eq_true.mp all s hs

#print axioms excluded_reject

#print axioms impossible
end Phase
end FraenkelSixSet.General

namespace FraenkelSixSet.General

open Finset
open scoped BigOperators

private def binaryNum (i : I) := 2^i.val
private def binaryPhase (i : I) : ℕ := (#[0,16,24,28,30,31] : Array ℕ)[i.val]!
private def residue63 (x : ZMod 63) : Residue := ⟨x.val,ZMod.val_lt x⟩

private theorem order_binary (p : I → ℕ) (hp : (List.ofFn p).Perm [1,2,4,8,16,32]) :
    ∃ e : Equiv.Perm I, ∀ i, p (e i) = binaryNum i := by
  have mem (i : I) : binaryNum i ∈ List.ofFn p := hp.mem_iff.mpr
    ((by decide +kernel : ∀ i : I, binaryNum i ∈ [1,2,4,8,16,32]) i)
  have avail (i : I) : ∃ j, p j = binaryNum i := List.mem_ofFn.mp (mem i)
  choose f hf using avail
  have inj : Function.Injective f := by
    intro i j eqn
    apply (by decide +kernel : ∀ i j : I, binaryNum i = binaryNum j → i=j) i j
    rw [← hf i, ← hf j, eqn]
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,hf⟩

private theorem binary_shift_hit : ∀ (i : I) (x : Residue) (y : ZMod 63),
    (if ((-(binaryNum i : ZMod 63))*((x.val : ZMod 63)-y)).val < binaryNum i then 1 else 0 : ℕ) =
    hit (binaryNum i) (x-residue63 y) := by decide +kernel

private theorem shifts_of_single_cover {p : I → ℕ} {r : I → ZMod 63} (e : Equiv.Perm I)
    (nums : ∀ i, p (e i)=binaryNum i) (hc : ∀ x, ∑ i, indicator 63 (p i) (r i) x = 1) :
    ∀ i, r (e i) = (binaryPhase i : ZMod 63) + r (e 0) := by
  let a (i : I) := residue63 (r (e i)-r (e 0))
  have zero : a 0=0 := by simp [a,residue63]
  have covers (x : Residue) : count (a 5) (a 4) (a 3) (a 2) (a 1) 0 x = 1 := by
    let y : ZMod 63 := (x.val : ZMod 63)+r (e 0)
    have H : (∑ i, indicator 63 (p (e i)) (r (e i)) y) = 1 := (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans (hc y)
    have each (i : I) : indicator 63 (p (e i)) (r (e i)) y = hit (binaryNum i) (x-a i) := by
      unfold indicator saw
      rw [nums, show y-r (e i) = (x.val : ZMod 63)-(r (e i)-r (e 0)) by dsimp [y]; ring]
      exact binary_shift_hit i x _
    simp_rw [each] at H
    rw [Fin.sum_univ_six] at H
    change hit 1 (x-a 0) + hit 2 (x-a 1) + hit 4 (x-a 2) + hit 8 (x-a 3) +
      hit 16 (x-a 4) + hit 32 (x-a 5) = 1 at H
    rw [zero] at H
    unfold count
    omega
  obtain ⟨h5,h4,h3,h2,h1⟩ := normalized_unique _ _ _ _ _ covers
  have numbers (i : I) : a i = residue63 (binaryPhase i : ZMod 63) := by
    fin_cases i
    · exact zero
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  intro i
  apply sub_eq_iff_eq_add.mp
  have eqn := congrArg (fun z : Residue => (z.val : ZMod 63)) (numbers i)
  simpa only [a,residue63,ZMod.natCast_zmod_val] using eqn

private theorem canonical_cover {p : I → ℕ} {r : I → ZMod 63} (e : Equiv.Perm I) (t : ZMod 63)
    (nums : ∀ i, p (e i) = binaryNum i) (ph : ∀ i, r (e i) = (binaryPhase i : ZMod 63)+t) :
    Covered 63 p r := by
  refine ⟨1, fun x => ?_⟩
  have calc0 : ∀ y : ZMod 63, (∑ i, indicator 63 (binaryNum i) (binaryPhase i) y) = 1 := by decide +kernel
  rw [← Fintype.sum_equiv e (fun i => indicator 63 (p (e i)) (r (e i)) x)
    (fun i => indicator 63 (p i) (r i) x) (fun _ => rfl)]
  have terms (i : I) : indicator 63 (p (e i)) (r (e i)) x =
      indicator 63 (binaryNum i) (binaryPhase i) (x-t) := by
    simp only [nums,ph,indicator,saw]
    rw [show x-((binaryPhase i : ZMod 63)+t) = x-t-(binaryPhase i : ZMod 63) by ring]
    rfl
  simp_rw [terms]
  exact calc0 _

private theorem binary_phase_inverse (i : I) : (binaryPhase i : ZMod 63) =
    32 - (2*(binaryNum i : ZMod 63))⁻¹ :=
  (by decide +kernel : ∀ i : I, (binaryPhase i : ZMod 63) = 32 - (2*(binaryNum i : ZMod 63))⁻¹) i

private theorem binary_inverse_scale (u : (ZMod 63)ˣ) (i : I) :
    (2*((u : ZMod 63)*(binaryNum i : ZMod 63)))⁻¹ =
      (↑u⁻¹ : ZMod 63) * (2*(binaryNum i : ZMod 63))⁻¹ := by
  have facts : ∀ (v : ZMod 63) (i : I), v.val.Coprime 63 →
      (2*(v*(binaryNum i : ZMod 63)))⁻¹ = v⁻¹*(2*(binaryNum i : ZMod 63))⁻¹ := by decide +kernel
  simpa only [ZMod.inv_coe_unit] using facts u i (ZMod.val_coe_unit_coprime u)

/-- The six-set prediction uses a common translation and a unit applied to
all six density numerators. All formulae for the parameters are modulo q. -/
def Canonical (q : ℕ) (p : I → ℕ) (r : I → ZMod q) : Prop :=
  q=63 ∧ ∃ (u : (ZMod q)ˣ) (γ : ZMod q) (e : Equiv.Perm I), ∀ i,
    (p (e i) : ZMod q) = (u : ZMod q)*2^i.val ∧ r (e i)=γ-(2*(p (e i) : ZMod q))⁻¹

end FraenkelSixSet.General
namespace FraenkelSixSet.General

open Finset
open scoped BigOperators

private theorem scale_cover_forward {q : ℕ} [NeZero q] {p : I → ℕ} {r : I → ZMod q}
    (s : (ZMod q)ˣ) (hA : Admissible q (scaledP s p)) (h : PotentialConstant q p r) :
    Covered q (scaledP s p) (scaledR s r) := by
  apply potential_covered hA
  intro x
  change potential q (scaledP s p) (scaledR s r) x = potential q (scaledP s p) (scaledR s r) 0
  rw [scale_potential, scale_potential, mul_zero]
  exact h _

private theorem scale_cover_backward {q : ℕ} [NeZero q] {p : I → ℕ} {r : I → ZMod q}
    (s : (ZMod q)ˣ) (ha : Admissible q p) (hA : Admissible q (scaledP s p))
    (h : Covered q (scaledP s p) (scaledR s r)) : Covered q p r := by
  apply potential_covered ha
  intro x
  have hh : potential q (scaledP s p) (scaledR s r) ((↑s⁻¹ : ZMod q)*x) =
      potential q (scaledP s p) (scaledR s r) 0 := covered_potential hA h _
  rw [scale_potential, scale_potential, mul_zero, ← mul_assoc] at hh
  simpa only [Units.mul_inv, one_mul, potential] using hh

private theorem canonical_from_normalized {p : I → ℕ} {r : I → ZMod 63}
    (u : (ZMod 63)ˣ) (hA : Admissible 63 (scaledP u⁻¹ p))
    (hc : Covered 63 (scaledP u⁻¹ p) (scaledR u⁻¹ r))
    (hp : (List.ofFn (scaledP u⁻¹ p)).Perm [1,2,4,8,16,32]) : Canonical 63 p r := by
  obtain ⟨e,nums⟩ := order_binary _ hp
  obtain ⟨c,hc⟩ := hc
  have mass := covered_mass hA hc
  have hsum : (∑ i, scaledP u⁻¹ p i) = 63 := by
    rw [← Fin.sum_ofFn]
    exact hp.sum_eq.trans (by decide)
  have hc1 : c=1 := by omega
  subst c
  have ph := shifts_of_single_cover e nums hc
  let t := scaledR u⁻¹ r (e 0)
  refine ⟨rfl, u, (↑u⁻¹ : ZMod 63)*(32+t), e, fun i => ?_⟩
  have pp : (p (e i) : ZMod 63) = (u : ZMod 63)*(binaryNum i : ℕ) := by
    have vv := congrArg (fun n : ℕ => (n : ZMod 63)) (nums i)
    change (((↑u⁻¹ : ZMod 63)*(p (e i) : ZMod 63)).val : ZMod 63) = _ at vv
    rw [ZMod.natCast_zmod_val] at vv
    rw [← vv, ← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨by simpa only [binaryNum, Nat.cast_pow, Nat.cast_ofNat] using pp, ?_⟩
  have ru : r (e i) = (↑u⁻¹ : ZMod 63)*scaledR u⁻¹ r (e i) := by
    simp [scaledR, ← mul_assoc]
  calc
    r (e i) = (↑u⁻¹ : ZMod 63)*((binaryPhase i : ZMod 63)+t) := ru.trans (congrArg _ (ph i))
    _ = _ := by rw [pp, binary_inverse_scale, binary_phase_inverse]; ring

private theorem covered_from_canonical {q : ℕ} {p : I → ℕ} {r : I → ZMod q}
    (ha : Admissible q p) (h : Canonical q p r) : Covered q p r := by
  obtain ⟨rfl,u,γ,e,hh⟩ := h
  have pp (i : I) : (p (e i) : ZMod 63) = (u : ZMod 63)*(binaryNum i : ℕ) := by
    simpa only [binaryNum,Nat.cast_pow,Nat.cast_ofNat] using (hh i).1
  have nums (i : I) : scaledP u⁻¹ p (e i) = binaryNum i := by
    unfold scaledP
    rw [pp, ← mul_assoc, Units.inv_mul, one_mul]
    exact ZMod.val_natCast_of_lt ((by decide +kernel : ∀ i : I, binaryNum i < 63) i)
  have ph (i : I) : scaledR u⁻¹ r (e i) = (binaryPhase i : ZMod 63) + ((u : ZMod 63)*γ-32) := by
    unfold scaledR
    rw [(hh i).2, pp, binary_inverse_scale, binary_phase_inverse]
    simp only [inv_inv, mul_sub, ← mul_assoc, Units.mul_inv, one_mul]
    ring
  apply scale_cover_backward u⁻¹ ha (scale_admissible ha u⁻¹ (e 0) (nums 0))
  exact canonical_cover e _ nums ph

private theorem covering_from_normalized_classification
    (classify : ∀ {q : ℕ} {p : I → ℕ} {r : I → ZMod q}, Admissible q p → Covered q p r →
      (∃ i, p i = 1) → q=63 ∧ (List.ofFn p).Perm [1,2,4,8,16,32])
    {q : ℕ} {p : I → ℕ} {r : I → ZMod q} (ha : Admissible q p) :
    Covered q p r ↔ Canonical q p r := by
  refine ⟨fun hc => ?_, covered_from_canonical ha⟩
  let _ : NeZero q := ⟨by have := ha.period; omega⟩
  have hpot := covered_potential ha hc
  obtain ⟨k,hk⟩ := exists_unit ha (sine_rows ha hpot)
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime (p k) hk
  have hu : (u : ZMod q) = p k := ZMod.coe_unitOfCoprime ..
  have hone : scaledP u⁻¹ p k = 1 := by
    unfold scaledP
    rw [← hu, Units.inv_mul, ZMod.val_one'' (by have := ha.period; omega)]
  have hA := scale_admissible ha u⁻¹ k hone
  have hC := scale_cover_forward u⁻¹ hA hpot
  obtain ⟨hq,hperm⟩ := classify hA hC ⟨k,hone⟩
  subst q
  exact canonical_from_normalized u hA hC hperm

end FraenkelSixSet.General

namespace FraenkelSixSet.General

open Finset
open scoped BigOperators

/-- Every integer belongs to exactly one of the six floor Beatty sequences. -/
noncomputable def IntegerPartition (q : ℕ) (p : I → ℕ) (r : I → ℤ) : Prop := by
  classical
  exact ∀ x : ℤ, (∑ i, if ∃ n : ℤ, n*(q:ℤ)/(p i:ℤ)+r i = x then 1 else 0 : ℕ) = 1

private theorem single_binary_scaling : ∀ a : ZMod 63,
    (∑ i : I, (a*2^i.val).val) = 63 →
      (List.ofFn (fun i : I => (a*2^i.val).val)).Perm [1,2,4,8,16,32] := by
  decide +kernel

private theorem disjoint_from_classification
    (classify : ∀ {Q : ℕ} {P : I → ℕ} {R : I → ZMod Q},
      Admissible Q P → Covered Q P R → Canonical Q P R) {q : ℕ} {p : I → ℕ} (r : I → ℤ)
    (hq : 3 ≤ q) (hb : ∀ i, 0 < p i ∧ p i < q) (hd : Function.Injective p)
    (hp : univ.gcd (fun i => (p i).gcd q) = 1) (hc : IntegerPartition q p r) :
    q = 63 ∧ ∃ e : Equiv.Perm I, ∀ i : I, p (e i) = 2^i.val ∧
      (r (e i) : ZMod 63) = (r (e 0) : ZMod 63) + ((32-2^(5-i.val) : ℕ) : ZMod 63) := by
  classical
  let _ : NeZero q := ⟨by omega⟩
  have cover (x : ZMod q) : ∑ i, indicator q (p i) (r i : ZMod q) x = 1 := by
    have step (i : I) : (if ∃ n : ℤ, n*(q:ℤ)/(p i:ℤ)+r i = (x.val : ℤ)
        then 1 else 0 : ℕ) = indicator q (p i) (r i : ZMod q) x := by
      rw [integer_floor_indicator (hb i).1 (hb i).2, Int.cast_natCast, ZMod.natCast_zmod_val]
      unfold indicator
      split <;> decide
    simpa only [step] using hc (x.val : ℤ)
  have mass : (∑ i, p i) = q := by
    have h := potential_telescopes (fun i => (hb i).2) cover q
    rw [ZMod.natCast_self] at h
    have z : (q:ℤ)*((q:ℤ) - (∑ i, p i : ℕ)) = 0 := by
      simp only [Nat.cast_one,mul_one] at h
      omega
    have eqn := (mul_eq_zero.mp z).resolve_left (show (q:ℤ) ≠ 0 by omega)
    exact_mod_cast (sub_eq_zero.mp eqn).symm
  have ha : Admissible q p := by
    refine ⟨hq,hb,hd,hp,?_⟩
    intro s ne proper divides
    have pos : 0 < ∑ i ∈ s, p i := sum_pos (fun i _ => (hb i).1) ne
    have comp : sᶜ.Nonempty := Finset.ne_empty_iff_nonempty.mp (fun e => proper ((compl_eq_empty_iff s).1 e))
    have rest : 0 < ∑ i ∈ sᶜ, p i := sum_pos (fun i _ => (hb i).1) comp
    have add := s.sum_add_sum_compl p
    have := Nat.le_of_dvd pos divides
    omega
  obtain ⟨rfl,u,γ,f,hh⟩ := classify ha ⟨1,cover⟩
  have vals (i : I) : p (f i) = ((u : ZMod 63)*2^i.val).val := by
    simpa only [ZMod.val_natCast_of_lt (hb (f i)).2] using congrArg ZMod.val (hh i).1
  have total : (∑ i : I, ((u : ZMod 63)*2^i.val).val) = 63 := by
    simp_rw [← vals]
    exact (Fintype.sum_equiv f (fun i => p (f i)) p (fun _ => rfl)).trans mass
  have perm := single_binary_scaling (u : ZMod 63) total
  simp_rw [← vals] at perm
  obtain ⟨e,he⟩ := order_binary p ((f.ofFn_comp_perm p).symm.trans perm)
  have phases := shifts_of_single_cover e he cover
  refine ⟨rfl,e,fun i => ⟨he i,?_⟩⟩
  have formula : binaryPhase i = 32-2^(5-i.val) :=
    (by decide +kernel : ∀ j : I, binaryPhase j = 32-2^(5-j.val)) i
  rw [← formula, add_comm]
  exact phases i


end FraenkelSixSet.General

namespace FraenkelSixSet.General
namespace Census

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private theorem insertNat_perm (x : ℕ) (s : List ℕ) : (insertNat x s).Perm (x :: s) := by
  induction s with
  | nil => exact .rfl
  | cons y ys ih =>
    by_cases h : x ≤ y
    · simp [insertNat,h]
    · simpa [insertNat,h] using (ih.cons y).trans (List.Perm.swap x y ys)

private def rep : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (rep xs)

private theorem rep_perm (s : List ℕ) : (rep s).Perm s := by
  induction s with
  | nil => exact .rfl
  | cons x xs ih => exact (insertNat_perm x _).trans (ih.cons x)

private def leadsTo (q a b : ℕ) : Bool :=
  magnitude q (2*b) == a || magnitude q (3*b) == a

private def unmet (q : ℕ) (s : List ℕ) (a : ℕ) : Bool :=
  (a.gcd q == 1) && !(s.any (leadsTo q a))

private def nextVertices (q : ℕ) (s : List ℕ) : List ℕ :=
  match s.find? (unmet q s) with
  | some a => (growthOptions q a).filter (leadsTo q a)
  | none => s.flatMap (growthOptions q)

private def forcedSearch (q : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0,s => if (s.find? (unmet q s)).isNone then [rep s] else []
  | n+1,s => (((nextVertices q s).filter (fun x => !(s.contains x))).eraseDups).flatMap
      (fun x => forcedSearch q n (x :: s))

private def smallPool (q : ℕ) : List ℕ := (List.range (q/2+1)).filter (fun x => 1 < x)

private def unsigned (q : ℕ) : List (List ℕ) :=
  if q ≤ 33 then ((smallPool q).sublistsLen 5).map (1 :: ·) else forcedSearch q 5 [1]

private def signs (q : ℕ) : List ℕ → List (List ℕ)
  | [] => [[]]
  | m :: t =>
    (if m = 1 then [1] else [m,q-m]).flatMap (fun a => (signs q t).map (a :: ·))

private def gridPasses (q : ℕ) (s : List ℕ) : Bool :=
  s.all (fun a => decide (scale ≤ (s.map (fun b => if b = a then 0 else gridEntry q a b)).sum))

private def balances (q : ℕ) (s : List ℕ) : Bool :=
  s.sum % q == 0 && s.sublists.all
    (fun t => t.isEmpty || t.length == s.length || !(t.sum % q == 0))

private def survivors (q : ℕ) :=
  (((unsigned q).filter (gridPasses q)).flatMap (signs q)).filter (balances q)
private def recorded : ℕ → List (List ℕ)
  | 17 => [[1,15,3,4,5,6],
      [1,15,3,12,11,9],
      [1,15,14,6,7,8],
      [1,2,13,5,6,7],
      [1,14,13,5,10,8],
      [1,3,4,11,7,8]]
  | 19 => [[1,17,16,15,14,13],
      [1,17,3,4,5,8],
      [1,17,3,4,6,7],
      [1,17,3,14,13,9],
      [1,17,3,14,12,10],
      [1,17,3,13,12,11],
      [1,17,16,6,7,10],
      [1,17,16,6,8,9],
      [1,2,3,12,11,9],
      [1,2,15,14,13,12],
      [1,2,15,5,6,9],
      [1,2,15,5,7,8],
      [1,17,4,13,12,10],
      [1,17,15,7,8,9],
      [1,2,14,6,7,8],
      [1,16,15,5,12,8],
      [1,16,15,5,11,9],
      [1,16,4,13,12,11],
      [1,3,4,13,7,10],
      [1,3,4,13,8,9],
      [1,16,14,6,11,9],
      [1,3,5,12,8,9],
      [1,15,14,6,11,10],
      [1,14,13,12,8,9]]
  | 23 => [[1,21,3,4,6,11],
      [1,21,3,4,8,9],
      [1,21,20,18,17,15],
      [1,21,20,6,10,11],
      [1,21,4,17,15,11],
      [1,2,19,7,8,9],
      [1,21,4,16,15,12],
      [1,21,19,7,10,11],
      [1,2,18,17,16,15],
      [1,2,18,6,8,11],
      [1,20,19,5,15,9],
      [1,3,4,17,9,12],
      [1,20,19,8,9,12],
      [1,3,4,14,13,11],
      [1,20,18,6,15,9],
      [1,3,18,6,8,10],
      [1,20,18,6,13,11],
      [1,3,18,7,8,9]]
  | 63 => [[1,2,4,8,16,32]]
  | _ => []

private theorem phase17 : (recorded 17).all (Phase.reject 17) = true :=
  List.all_eq_true.mpr fun s hs => Phase.excluded_reject (q:=17) (s:=s) (by simpa only [recorded,Phase.excluded] using hs)
private theorem phase19 : (recorded 19).all (Phase.reject 19) = true :=
  List.all_eq_true.mpr fun s hs => Phase.excluded_reject (q:=19) (s:=s) (by simpa only [recorded,Phase.excluded] using hs)
private theorem phase23 : (recorded 23).all (Phase.reject 23) = true :=
  List.all_eq_true.mpr fun s hs => Phase.excluded_reject (q:=23) (s:=s) (by simpa only [recorded,Phase.excluded] using hs)

private def periods : List ℕ := [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,35,37,40,41,43,47,49,52,53,55,56,61,63,65,71,73,80,82,91,95,97,104,107,109,121,122,143,145,146,161,163,182,215,217,242,244,323,325,364,365,485,487,728,730]

private def census (q : ℕ) : Bool := (survivors q).all ((recorded q).contains ·)

private def cycleTest (q : ℕ) :=
  (List.range 7).any (fun a => (List.range 7).any (fun b =>
    decide (1 ≤ a+b ∧ a+b ≤ 6 ∧ (q ∣ 2^a*3^b-1 ∨ q ∣ 2^a*3^b+1))))

private theorem period_table : ((List.range 731).filter
    (fun q => decide (3 ≤ q) && (decide (q ≤ 33) || cycleTest q))).all periods.contains = true := by
  decide +kernel

private theorem period_mem {q : ℕ} {p : I → ℕ} (ha : Admissible q p) (h : RangeAndGrowth q p) :
    q ∈ periods := by
  have hq := ha.period
  have hh : q < 731 ∧ (q ≤ 33 ∨ cycleTest q = true) := by
    rcases h with h | ⟨hq',⟨a,b,hab1,hab2,hd⟩,_⟩
    · exact ⟨by omega, Or.inl h⟩
    · refine ⟨by omega, Or.inr (List.any_eq_true.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩)⟩
      exact List.any_eq_true.mpr ⟨b,List.mem_range.mpr (by omega),decide_eq_true ⟨hab1,hab2,hd⟩⟩
  apply List.contains_iff_mem.mp (List.all_eq_true.mp period_table q ?_)
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hh.1, by simpa [hq] using hh.2⟩

/-- Any proper part containing the root has a neighbor outside it. -/
private theorem grows_crossing {q : ℕ} {target current : List ℕ} (h : Grows q target)
    (one : 1 ∈ current) (outside : ∃ x ∈ target, x ∉ current) :
    ∃ x ∈ target, x ∉ current ∧ ∃ y ∈ current, Neighbor q x y := by
  induction h with
  | root =>
    obtain ⟨x,hx,hn⟩ := outside
    have he : x = 1 := List.mem_singleton.mp hx
    subst x
    exact (hn one).elim
  | @step s x hg hx hy ih =>
    by_cases tail : ∃ b ∈ s, b ∉ current
    · obtain ⟨b,hb,hb',y,hy',edge⟩ := ih tail
      exact ⟨b,List.mem_cons_of_mem _ hb,hb',y,hy',edge⟩
    · have inside (b : ℕ) (hb : b ∈ s) : b ∈ current := by
        by_contra hn
        exact tail ⟨b,hb,hn⟩
      obtain ⟨b,hb,hb'⟩ := outside
      rcases List.mem_cons.mp hb with eq | hs
      · subst b
        obtain ⟨y,hy,edge⟩ := hy
        exact ⟨x,List.mem_cons_self,hb',y,inside y hy,edge⟩
      · exact (hb' (inside b hs)).elim

private theorem successor_neighbor {q a b : ℕ} (pos : 0 < q) (ha : a.Coprime q)
    (ab : leadsTo q a b = true) : Neighbor q b a := by
  let _ : NeZero q := ⟨pos.ne'⟩
  have hd : ∃ d : ℕ, (d = 2 ∨ d = 3) ∧ magnitude q (d*b) = a := by
    rcases Bool.or_eq_true_iff.mp ab with h|h
    · exact ⟨2,Or.inl rfl,beq_iff_eq.mp h⟩
    · exact ⟨3,Or.inr rfl,beq_iff_eq.mp h⟩
  obtain ⟨d,choice,he⟩ := hd
  have hu := (ZMod.isUnit_iff_coprime a q).2 ha
  have sign := mag_sign (a:=d*b) pos
  rw [he] at sign
  have prod : IsUnit ((d : ZMod q) * b) := by
    rw [← Nat.cast_mul]
    rcases sign with eqn|eqn
    · rwa [← eqn]
    · have hneg : IsUnit (-((d*b : ℕ) : ZMod q)) := eqn ▸ hu
      simpa using hneg
  exact ⟨d,choice,(ZMod.isUnit_iff_coprime _ _).1 (IsUnit.mul_iff.mp prod).1,Or.inl he⟩

private theorem growth_root {q : ℕ} {s : List ℕ} (h : Grows q s) : 1 ∈ s := by
  induction h with
  | root => simp
  | step _ _ _ ih => exact List.mem_cons_of_mem _ ih

private theorem forced_complete {q : ℕ} (pos : 0 < q) {t : List ℕ} (hg : Grows q t)
    (nd : t.Nodup) (bound : ∀ x ∈ t, x ≤ q/2)
    (edges : ∀ a ∈ t, a.Coprime q → ∃ b ∈ t, leadsTo q a b = true)
    (n : ℕ) (s : List ℕ) (one : 1 ∈ s) (subset : s ⊆ t) (ns : s.Nodup)
    (len : s.length+n = t.length) : ∃ u ∈ forcedSearch q n s, u.Perm t := by
  induction n generalizing s with
  | zero =>
    have perm := (ns.subperm subset).perm_of_length_le (by omega)
    have none : s.find? (unmet q s) = none := by
      apply List.find?_eq_none.mpr
      intro a ha contra
      have hh := Bool.and_eq_true_iff.mp contra
      have hunit : a.Coprime q := beq_iff_eq.mp hh.1
      obtain ⟨b,hb,edge⟩ := edges a (subset ha) hunit
      have present : s.any (leadsTo q a) = true :=
        List.any_eq_true.mpr ⟨b,perm.mem_iff.mpr hb,edge⟩
      simpa [present] using hh.2
    refine ⟨rep s, by simp [forcedSearch,none], (rep_perm _).trans perm⟩
  | succ n ih =>
    have outside : ∃ x ∈ t, x ∉ s := by
      by_contra! h
      have H := (nd.subperm (fun _ hx => h _ hx)).length_le
      omega
    have step : ∃ x ∈ nextVertices q s, x ∈ t ∧ x ∉ s := by
      cases found : s.find? (unmet q s) with
      | none =>
        obtain ⟨x,hxt,hxs,y,hys,edge⟩ := grows_crossing hg one outside
        refine ⟨x,?_,hxt,hxs⟩
        rw [nextVertices,found]
        refine List.mem_flatMap.mpr ⟨y,hys,?_⟩
        exact mem_growthOptions pos (by have := bound x hxt; omega) edge
      | some a =>
        have ha := List.mem_of_find?_eq_some found
        have hit : unmet q s a = true := List.find?_some found
        have hh := Bool.and_eq_true_iff.mp hit
        have unit : a.Coprime q := beq_iff_eq.mp hh.1
        obtain ⟨b,hbt,edge⟩ := edges a (subset ha) unit
        have hbs : b ∉ s := by
          intro hb
          have present : s.any (leadsTo q a) = true := List.any_eq_true.mpr ⟨b,hb,edge⟩
          simpa [present] using hh.2
        refine ⟨b,?_,hbt,hbs⟩
        rw [nextVertices,found]
        apply List.mem_filter.mpr ⟨?_,edge⟩
        exact mem_growthOptions pos (by have := bound b hbt; omega) (successor_neighbor pos unit edge)
    obtain ⟨x,hx,hxt,hxs⟩ := step
    have hs' : x :: s ⊆ t := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact hxt
      · exact subset hb
    obtain ⟨u,hu,pu⟩ := ih (x :: s) (List.mem_cons_of_mem _ one) hs'
      (List.nodup_cons.mpr ⟨hxs,ns⟩) (by simp; omega)
    refine ⟨u,List.mem_flatMap.mpr ⟨x,?_,hu⟩,pu⟩
    exact List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨hx,by simpa using hxs⟩)

private theorem unsigned_complete {q : ℕ} {p : I → ℕ} (ha : Admissible q p)
    (h1 : ∃ i, p i = 1) (grow : RangeAndGrowth q p) (sinRows : SineRows q p) :
    ∃ s ∈ unsigned q, s.Perm (List.ofFn (fun i => magnitude q (p i))) := by
  let m := fun i => magnitude q (p i)
  let l := List.ofFn m
  have hlen : l.length = 6 := List.length_ofFn
  have hb (x : ℕ) (hx : x ∈ l) : 0 < x ∧ x ≤ q/2 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨mag_pos (ha.bounds i).1 (ha.bounds i).2,by have := mag_half q (p i); dsimp [m]; omega⟩
  by_cases hsmall : q ≤ 33
  · obtain ⟨i,hi⟩ := h1
    have hper := ha.period
    have hmem : 1 ∈ l := List.mem_ofFn.mpr ⟨i,by
      simp only [m,hi,magnitude,Nat.mod_eq_of_lt (by omega : 1 < q)]; omega⟩
    have hn : l.Nodup := List.nodup_ofFn_ofInjective (mark_inj ha)
    have tail := List.perm_cons_erase hmem
    have tailnodup := (List.nodup_cons.mp (tail.nodup_iff.mp hn)).2
    have sub : l.erase 1 ⊆ smallPool q := by
      intro x hx
      have hh := hb x (List.mem_of_mem_erase hx)
      have hne : x ≠ 1 := fun h => hn.not_mem_erase (h ▸ hx)
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr (by omega),by simp; omega⟩
    obtain ⟨v,vperm,vsub⟩ := tailnodup.subperm sub
    have vlen : v.length = 5 := by
      have ht := tail.length_eq
      change l.length = (l.erase 1).length+1 at ht
      have hv := vperm.length_eq
      omega
    refine ⟨1 :: v, ?_, (vperm.cons 1).trans tail.symm⟩
    rw [unsigned,ite_eq_left hsmall]
    exact List.mem_map.mpr ⟨v,List.mem_sublistsLen.mpr ⟨vsub,vlen⟩,rfl⟩
  · obtain (hs | ⟨_,_,s,hg,hp⟩) := grow
    · contradiction
    have many : 34 ≤ q := by omega
    have sd : s.Nodup := hp.nodup_iff.mpr (List.nodup_ofFn_ofInjective (mark_inj ha))
    have se : ∀ a ∈ s, a.Coprime q → ∃ b ∈ s, leadsTo q a b = true := by
      intro a hh unit
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp (hp.mem_iff.mp hh)
      have uk : (p k).Coprime q := by
        change (magnitude q (p k)).gcd q = 1 at unit
        rwa [gcd_mag (ha.bounds k).2] at unit
      obtain ⟨i,_,_,d,hd,eqn⟩ := small_neighbor ha sinRows many k uk
      refine ⟨magnitude q (p i),hp.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩),?_⟩
      rcases hd with rfl | ⟨rfl,_⟩ <;> simp [leadsTo,eqn]
    have slen : s.length = 6 := hp.length_eq.trans hlen
    obtain ⟨t,ht,pt⟩ := forced_complete (q:=q) (by omega) hg sd
      (fun x hx => (hb x (hp.mem_iff.mp hx)).2) se 5 [1] (by simp)
      (by simpa using growth_root hg) (by simp) (by simp [slen])
    exact ⟨t,by simpa [unsigned,hsmall] using ht,pt.trans hp⟩

private theorem signs_complete {q : ℕ} (g : ℕ → ℕ) (s : List ℕ)
    (h : ∀ m ∈ s, (if m = 1 then g m = 1 else g m = m ∨ g m = q-m)) :
    s.map g ∈ signs q s := by
  induction s with
  | nil => simp [signs]
  | cons m s ih =>
    apply List.mem_flatMap.mpr ⟨g m,?_,List.mem_map.mpr ⟨s.map g,ih (fun a ha =>
      h a (List.mem_cons_of_mem _ ha)),rfl⟩⟩
    have hh := h m (by simp)
    by_cases hm : m = 1 <;> simpa [hm] using hh

private theorem grid_complete {q : ℕ} {p : I → ℕ} (ha : Admissible q p)
    (hg : GridRows q p) {s : List ℕ} (hs : s.Perm (List.ofFn (fun i => magnitude q (p i)))) :
    gridPasses q s = true := by
  apply List.all_eq_true.mpr
  intro a h
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp (hs.mem_iff.mp h)
  let m := fun i => magnitude q (p i)
  let f := fun b => if b = m k then 0 else gridEntry q (m k) b
  have sum := (hs.map f).sum_eq
  rw [List.map_ofFn,List.sum_ofFn] at sum
  apply decide_eq_true
  change scale ≤ (s.map f).sum
  rw [sum]
  simpa only [f,m,Function.comp_apply,(mark_inj ha).eq_iff] using hg k

private theorem balanced_complete {q : ℕ} {p : I → ℕ} (ha : Admissible q p)
    (total : q ∣ ∑ i, p i) {s : List ℕ} (hs : s.Perm (List.ofFn p)) : balances q s = true := by
  have slen : s.length = 6 := hs.length_eq.trans List.length_ofFn
  have stotal : q ∣ s.sum := by simpa only [hs.sum_eq,List.sum_ofFn] using total
  unfold balances
  refine Bool.and_eq_true_iff.mpr ⟨by simpa using Nat.mod_eq_zero_of_dvd stotal, List.all_eq_true.mpr ?_⟩
  intro t ht
  have sub := List.mem_sublists.mp ht
  by_cases hnil : t = []
  · simp [hnil]
  by_cases hall : t.length = s.length
  · simp [hall]
  have hlt : t.length < 6 := by have := sub.length_le; omega
  have hp : s.Perm ((List.finRange 6).map p) := by simpa only [List.ofFn_eq_map] using hs
  obtain ⟨v,hvt,vsub⟩ := List.exists_perm_sublist sub hp
  obtain ⟨idx,hi,rfl⟩ := List.sublist_map_iff.mp vsub
  have hn := List.Nodup.sublist hi (List.nodup_finRange 6)
  have ilen : idx.length = t.length := by simpa using hvt.length_eq
  have hne : idx.toFinset.Nonempty := (List.toFinset_nonempty_iff _).mpr (by
    intro he
    rw [he] at ilen
    exact hnil (List.length_eq_zero_iff.mp ilen.symm))
  have hproper : idx.toFinset ≠ Finset.univ := by
    intro he
    have cc := congrArg Finset.card he
    rw [List.toFinset_card_of_nodup hn] at cc
    simp at cc
    omega
  have hnd := ha.proper idx.toFinset hne hproper
  rw [List.sum_toFinset p hn,hvt.sum_eq] at hnd
  have hmod : t.sum % q ≠ 0 := fun Hz => hnd (Nat.dvd_of_mod_eq_zero Hz)
  simp [hall,hmod]

private theorem recorded_complete (cert : periods.all census = true) {q : ℕ} {p : I → ℕ} (ha : Admissible q p)
    (total : q ∣ ∑ i, p i) (h1 : ∃ i, p i = 1) (grid : GridRows q p)
    (growth : RangeAndGrowth q p) (sinRows : SineRows q p) :
    ∃ s ∈ recorded q, (List.ofFn p).Perm s := by
  classical
  obtain ⟨s,hs,ps⟩ := unsigned_complete ha h1 growth sinRows
  let m := fun i => magnitude q (p i)
  let g := p ∘ Function.invFun m
  have hg (i : I) : g (m i) = p i := congrArg p (Function.leftInverse_invFun (mark_inj ha) i)
  have hp : (s.map g).Perm (List.ofFn p) := by
    have H := ps.map g
    rw [List.map_ofFn] at H
    exact (show g ∘ m = p from funext hg) ▸ H
  have hsgn := signs_complete (q:=q) g s (by
    intro a ha'
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (ps.mem_iff.mp ha')
    change m i = a at hi
    subst a
    rw [hg]
    by_cases hu : m i = 1
    · rw [ite_eq_left hu]
      obtain ⟨j,hj⟩ := h1
      have hperiod := ha.period
      have hmj : m j = 1 := by simp only [m,hj,magnitude,Nat.mod_eq_of_lt (by omega : 1 < q)]; omega
      have he : i = j := mark_inj ha (hu.trans hmj.symm)
      exact he ▸ hj
    · rw [ite_eq_right hu]
      have hlt := (ha.bounds i).2
      simp only [m,magnitude,Nat.mod_eq_of_lt hlt]
      omega)
  have hsieve : s.map g ∈ survivors q := List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨s,List.mem_filter.mpr ⟨hs,grid_complete ha grid ps⟩,hsgn⟩,balanced_complete ha total hp⟩
  have hcert := List.all_eq_true.mp cert q (period_mem ha growth)
  exact ⟨_,List.contains_iff_mem.mp (List.all_eq_true.mp hcert _ hsieve),hp.symm⟩

private theorem recorded_shape {q : ℕ} {s : List ℕ} (hs : s ∈ recorded q) :
    (q = 17 ∨ q = 19 ∨ q = 23) ∨ q = 63 ∧ s = [1,2,4,8,16,32] := by
  unfold recorded at hs
  split at hs <;> simp_all

private theorem census_3 : census 3 = true := by decide +kernel
private theorem census_4 : census 4 = true := by decide +kernel
private theorem census_5 : census 5 = true := by decide +kernel
private theorem census_6 : census 6 = true := by decide +kernel
private theorem census_7 : census 7 = true := by decide +kernel
private theorem census_8 : census 8 = true := by decide +kernel
private theorem census_9 : census 9 = true := by decide +kernel
private theorem census_10 : census 10 = true := by decide +kernel
private theorem census_11 : census 11 = true := by decide +kernel
private theorem census_12 : census 12 = true := by decide +kernel
private theorem census_13 : census 13 = true := by decide +kernel
private theorem census_14 : census 14 = true := by decide +kernel
private theorem census_15 : census 15 = true := by decide +kernel
private theorem census_16 : census 16 = true := by decide +kernel
private theorem census_17 : census 17 = true := by decide +kernel
private theorem census_18 : census 18 = true := by decide +kernel
private theorem census_19 : census 19 = true := by decide +kernel
private theorem census_20 : census 20 = true := by decide +kernel
private theorem census_21 : census 21 = true := by decide +kernel
private theorem census_22 : census 22 = true := by decide +kernel
private theorem census_23 : census 23 = true := by decide +kernel
private theorem census_24 : census 24 = true := by decide +kernel
private theorem census_25 : census 25 = true := by decide +kernel
private theorem census_26 : census 26 = true := by decide +kernel
private theorem census_27 : census 27 = true := by decide +kernel
private theorem census_28 : census 28 = true := by decide +kernel
private theorem census_29 : census 29 = true := by decide +kernel
private theorem census_30 : census 30 = true := by decide +kernel
private theorem census_31 : census 31 = true := by decide +kernel
private theorem census_32 : census 32 = true := by decide +kernel
private theorem census_33 : census 33 = true := by decide +kernel
private theorem census_35 : census 35 = true := by decide +kernel
private theorem census_37 : census 37 = true := by decide +kernel
private theorem census_40 : census 40 = true := by decide +kernel
private theorem census_41 : census 41 = true := by decide +kernel
private theorem census_43 : census 43 = true := by decide +kernel
private theorem census_47 : census 47 = true := by decide +kernel
private theorem census_49 : census 49 = true := by decide +kernel
private theorem census_52 : census 52 = true := by decide +kernel
private theorem census_53 : census 53 = true := by decide +kernel
private theorem census_55 : census 55 = true := by decide +kernel
private theorem census_56 : census 56 = true := by decide +kernel
private theorem census_61 : census 61 = true := by decide +kernel
private theorem census_63 : census 63 = true := by decide +kernel
private theorem census_65 : census 65 = true := by decide +kernel
private theorem census_71 : census 71 = true := by decide +kernel
private theorem census_73 : census 73 = true := by decide +kernel
private theorem census_80 : census 80 = true := by decide +kernel
private theorem census_82 : census 82 = true := by decide +kernel
private theorem census_91 : census 91 = true := by decide +kernel
private theorem census_95 : census 95 = true := by decide +kernel
private theorem census_97 : census 97 = true := by decide +kernel
private theorem census_104 : census 104 = true := by decide +kernel
private theorem census_107 : census 107 = true := by decide +kernel
private theorem census_109 : census 109 = true := by decide +kernel
private theorem census_121 : census 121 = true := by decide +kernel
private theorem census_122 : census 122 = true := by decide +kernel
private theorem census_143 : census 143 = true := by decide +kernel
private theorem census_145 : census 145 = true := by decide +kernel
private theorem census_146 : census 146 = true := by decide +kernel
private theorem census_161 : census 161 = true := by decide +kernel
private theorem census_163 : census 163 = true := by decide +kernel
private theorem census_182 : census 182 = true := by decide +kernel
private theorem census_215 : census 215 = true := by decide +kernel
private theorem census_217 : census 217 = true := by decide +kernel
private theorem census_242 : census 242 = true := by decide +kernel
private theorem census_244 : census 244 = true := by decide +kernel
private theorem census_323 : census 323 = true := by decide +kernel
private theorem census_325 : census 325 = true := by decide +kernel
private theorem census_364 : census 364 = true := by decide +kernel
private theorem census_365 : census 365 = true := by decide +kernel
private theorem census_485 : census 485 = true := by decide +kernel
private theorem census_487 : census 487 = true := by decide +kernel
private theorem census_728 : census 728 = true := by decide +kernel
private theorem census_730 : census 730 = true := by decide +kernel

private theorem all_census : periods.all census = true := by
  simp only [periods, List.all_cons, List.all_nil, Bool.true_and, census_3,
    census_4,
    census_5,
    census_6,
    census_7,
    census_8,
    census_9,
    census_10,
    census_11,
    census_12,
    census_13,
    census_14,
    census_15,
    census_16,
    census_17,
    census_18,
    census_19,
    census_20,
    census_21,
    census_22,
    census_23,
    census_24,
    census_25,
    census_26,
    census_27,
    census_28,
    census_29,
    census_30,
    census_31,
    census_32,
    census_33,
    census_35,
    census_37,
    census_40,
    census_41,
    census_43,
    census_47,
    census_49,
    census_52,
    census_53,
    census_55,
    census_56,
    census_61,
    census_63,
    census_65,
    census_71,
    census_73,
    census_80,
    census_82,
    census_91,
    census_95,
    census_97,
    census_104,
    census_107,
    census_109,
    census_121,
    census_122,
    census_143,
    census_145,
    census_146,
    census_161,
    census_163,
    census_182,
    census_215,
    census_217,
    census_242,
    census_244,
    census_323,
    census_325,
    census_364,
    census_365,
    census_485,
    census_487,
    census_728,
    census_730]
end Census

theorem finite_elimination {q : ℕ} {p : I → ℕ} {r : I → ZMod q} (ha : Admissible q p)
    (hc : Covered q p r) (total : q ∣ ∑ i, p i) (h1 : ∃ i, p i = 1)
    (grid : GridRows q p) (growth : RangeAndGrowth q p) :
    q = 63 ∧ (List.ofFn p).Perm [1,2,4,8,16,32] := by
  obtain ⟨s,hs,hp⟩ := Census.recorded_complete Census.all_census ha total h1 grid growth
    (sine_rows ha (covered_potential ha hc))
  rcases Census.recorded_shape hs with (h|h|h) | ⟨h,rfl⟩
  · subst q
    exact (Phase.impossible ha hc s hp (List.all_eq_true.mp Census.phase17 _ hs)).elim
  · subst q
    exact (Phase.impossible ha hc s hp (List.all_eq_true.mp Census.phase19 _ hs)).elim
  · subst q
    exact (Phase.impossible ha hc s hp (List.all_eq_true.mp Census.phase23 _ hs)).elim
  · exact ⟨h,hp⟩

#print axioms finite_elimination
end FraenkelSixSet.General

namespace FraenkelSixSet.General

/-- Six primitive rational Beatty rows give a perfect cover exactly for the
binary family of period 63, up to a unit, a common shift and reindexing. -/
theorem covering_fraenkel_six {q : ℕ} {p : I → ℕ} {r : I → ZMod q}
    (ha : Admissible q p) : Covered q p r ↔ Canonical q p r := by
  refine covering_from_normalized_classification ?_ ha
  intro Q P R hA hC h1
  have hs := sine_rows hA (covered_potential hA hC)
  have total : Q ∣ ∑ i, P i := by
    obtain ⟨c,hc⟩ := hC
    exact ⟨c,(covered_mass hA hc).symm⟩
  exact finite_elimination hA hC total h1 (grid_rows hA hs) (range_and_growth hA hs h1)

#print axioms covering_fraenkel_six

/-- The classification for the literal integer sets of floored multiples. -/
theorem covering_fraenkel_six_integer {q : ℕ} {p : I → ℕ} (r : I → ℤ)
    (ha : Admissible q p) : IntegerCover q p r ↔ Canonical q p (fun i => (r i : ZMod q)) :=
  (integerCover_iff r ha).trans (covering_fraenkel_six ha)

#print axioms covering_fraenkel_six_integer

end FraenkelSixSet.General

namespace FraenkelSixSet.General

open Finset
open scoped BigOperators

/-- A primitive disjoint covering has period 63. With numerators in ascending
order, the phase differences from the singleton row are 0,16,24,28,30,31. -/
theorem disjoint_fraenkel_six_integer {q : ℕ} {p : I → ℕ} (r : I → ℤ)
    (hq : 3 ≤ q) (hb : ∀ i, 0 < p i ∧ p i < q) (hd : Function.Injective p)
    (hp : univ.gcd (fun i => (p i).gcd q) = 1) (hc : IntegerPartition q p r) :
    q = 63 ∧ ∃ e : Equiv.Perm I, ∀ i : I, p (e i) = 2^i.val ∧
      (r (e i) : ZMod 63) = (r (e 0) : ZMod 63) + ((32-2^(5-i.val) : ℕ) : ZMod 63) :=
  disjoint_from_classification (fun hA hC => (covering_fraenkel_six hA).1 hC) r hq hb hd hp hc

#print axioms disjoint_fraenkel_six_integer

end FraenkelSixSet.General
