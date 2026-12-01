import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Broadcast density on the infinite truncated square tiling

Each grid point is replaced by the cycle of its north, east, south and west
ports. A port has one further edge to the opposite port across its grid edge.
Density is measured in the centered patches with side length twice the index.
-/

namespace CervantesHarrisBroadcast

open Finset Filter Topology

abbrev Vertex := ℤ × ℤ × Fin 4

def dx (p : Fin 4) : ℤ := ![0,1,0,-1] p
def dy (p : Fin 4) : ℤ := ![1,0,-1,0] p

def box (n : ℕ) : Finset Vertex :=
  (Icc (-(n : ℤ)) n) ×ˢ ((Icc (-(n : ℤ)) n) ×ˢ univ)

/-- Both endpoints of the underlying grid edge belong to the centered square. -/
def window (n : ℕ) : Finset Vertex := (box n).filter fun v =>
  decide (-(n : ℤ) ≤ v.1 + dx v.2.2 ∧ v.1 + dx v.2.2 ≤ n ∧
    -(n : ℤ) ≤ v.2.1 + dy v.2.2 ∧ v.2.1 + dy v.2.2 ≤ n)

noncomputable def boxFraction (D : Vertex → Bool) (n : ℕ) : ℝ :=
  ((window n).filter (fun v => D v)).card / ((window n).card : ℝ)

theorem mem_box {v : Vertex} {n : ℕ} :
    v ∈ box n ↔ -(n : ℤ) ≤ v.1 ∧ v.1 ≤ n ∧ -(n : ℤ) ≤ v.2.1 ∧ v.2.1 ≤ n := by
  simp [box, and_assoc]

theorem window_subset_box (n : ℕ) : window n ⊆ box n := filter_subset _ _

theorem box_subset_window_succ (n : ℕ) : box n ⊆ window (n+1) := by
  rintro ⟨x,y,p⟩ h
  obtain ⟨hx,hx',hy,hy'⟩ := mem_box.mp h
  dsimp only at hx hx' hy hy'
  apply mem_filter.mpr
  refine ⟨mem_box.mpr ⟨by push_cast; omega, by push_cast; omega,
    by push_cast; omega, by push_cast; omega⟩, ?_⟩
  fin_cases p <;> simp [dx,dy] <;> omega

theorem window_mono : Monotone window := by
  intro n m h v hv
  obtain ⟨hb, he⟩ := mem_filter.mp hv
  obtain ⟨hx,hx',hy,hy'⟩ := mem_box.mp hb
  simp only [decide_eq_true_eq] at he
  obtain ⟨a,b,c,d⟩ := he
  apply mem_filter.mpr
  exact ⟨mem_box.mpr ⟨by omega, by omega, by omega, by omega⟩,
    by simp only [decide_eq_true_eq]; exact ⟨by omega, by omega, by omega, by omega⟩⟩

/-- Towers in one complete period square, including all four ports. -/
def periodTowers (m : ℕ) (D : Vertex → Bool) : Finset (Fin m × Fin m × Fin 4) :=
  univ.filter fun v => D ((v.1 : ℕ), (v.2.1 : ℕ), v.2.2)

private def aligned (m q : ℕ) : Finset Vertex :=
  let span := Ico (-(q : ℤ) * m) ((q : ℤ) * m)
  span ×ˢ (span ×ˢ univ)

private def tileCoords (m : ℕ) [NeZero m] :
    Vertex ≃ (ℤ × ℤ) × (Fin m × Fin m × Fin 4) where
  toFun
    | (x,y,p) => ((((Int.divModEquiv m) x).1, ((Int.divModEquiv m) y).1),
      ((Int.divModEquiv m) x).2, ((Int.divModEquiv m) y).2, p)
  invFun
    | ((a,b),i,j,p) =>
      ((Int.divModEquiv m).symm (a,i), (Int.divModEquiv m).symm (b,j), p)
  left_inv := by
    rintro ⟨x,y,p⟩
    change ((Int.divModEquiv m).symm ((Int.divModEquiv m) x),
      (Int.divModEquiv m).symm ((Int.divModEquiv m) y), p) = (x,y,p)
    simp only [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨a,b⟩,i,j,p⟩
    simp only [Equiv.apply_symm_apply]

private theorem aligned_count (m q : ℕ) (hm : 0 < m) (D : Vertex → Bool)
    (hper : ∀ (a b : ℤ) (i j : Fin m) (p : Fin 4),
      D ((m:ℤ)*a+(i:ℕ), (m:ℤ)*b+(j:ℕ), p) = D ((i:ℕ), (j:ℕ), p)) :
    ((aligned m q).filter (fun v => D v)).card = (2*q)^2 * (periodTowers m D).card := by
  let : NeZero m := ⟨hm.ne'⟩
  let span := Ico (-(q : ℤ)) (q : ℤ)
  have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
  have hD (x y : ℤ) (p : Fin 4) :
      D (x,y,p) = D ((((Int.divModEquiv m) x).2 : ℕ), (((Int.divModEquiv m) y).2 : ℕ), p) := by
    have recov (z : ℤ) : (m:ℤ)*((Int.divModEquiv m) z).1 + (((Int.divModEquiv m) z).2 : ℕ) = z := by
      rw [mul_comm]
      exact (Int.divModEquiv m).symm_apply_apply z
    simpa only [recov] using hper ((Int.divModEquiv m x).1) ((Int.divModEquiv m y).1)
      ((Int.divModEquiv m x).2) ((Int.divModEquiv m y).2) p
  have tile_quot (z : ℤ) : ((Int.divModEquiv m) z).1 = z / m := rfl
  have h := Finset.card_equiv (s := (aligned m q).filter (fun v => D v))
      (t := (span ×ˢ span) ×ˢ periodTowers m D) (tileCoords m) (by
    rintro ⟨x,y,p⟩
    simp only [aligned, span, periodTowers, tileCoords, Equiv.coe_fn_mk, mem_product, mem_Ico,
      mem_filter, mem_univ, and_true, true_and, tile_quot,
      Int.le_ediv_iff_mul_le hm', Int.ediv_lt_iff_lt_mul hm']
    rw [hD x y p])
  have hspan : span.card = 2*q := by simp [span, Int.card_Ico]; omega
  rw [h, card_product, card_product, hspan]
  ring

private theorem window_between_periods (m n : ℕ) (hm : 0 < m) :
    aligned m (n/m) ⊆ window (n+1) ∧ window (n+1) ⊆ aligned m (n/m+2) := by
  have hlow : ((n/m : ℕ):ℤ)*m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
  have hnext : (n:ℤ) < ((n/m : ℕ) + 1 : ℕ)*(m:ℤ) := by
    rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ n hm
  have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
  have hhigh : (n:ℤ) + 1 < ((n/m : ℕ) + 2 : ℕ)*(m:ℤ) := by push_cast at *; nlinarith
  constructor
  · rintro ⟨x,y,p⟩ hv
    simp only [aligned, mem_product, mem_Ico, mem_univ, and_true, neg_mul] at hv
    simp only [window, box, mem_filter, mem_product, mem_Icc, mem_univ, and_true,
      decide_eq_true_eq, Nat.cast_add, Nat.cast_one]
    fin_cases p <;> norm_num [dx, dy] <;> omega
  · rintro ⟨x,y,p⟩ hv
    have := (Finset.mem_filter.mp hv).1
    simp only [box, mem_product, mem_Icc, mem_univ, and_true, Nat.cast_add, Nat.cast_one] at this
    simp only [aligned, mem_product, mem_Ico, mem_univ, and_true, neg_mul]
    omega

/-- Every square-periodic tower set has its fundamental-cell density in the centered edge windows. -/
theorem periodic_window_density (m : ℕ) (hm : 0 < m) (D : Vertex → Bool)
    (hper : ∀ (a b : ℤ) (i j : Fin m) (p : Fin 4),
      D ((m:ℤ)*a+(i:ℕ), (m:ℤ)*b+(j:ℕ), p) = D ((i:ℕ), (j:ℕ), p)) :
    Tendsto (boxFraction D) atTop (𝓝 (((periodTowers m D).card : ℝ) / (4 * (m:ℝ)^2))) := by
  let A : ℝ := (periodTowers m D).card
  let B : ℝ := 4 * (m:ℝ)^2
  have hB : 0 < B := by dsimp [B]; positivity
  have full (q : ℕ) : ((aligned m q).card : ℝ) = (2*(q:ℝ))^2 * B := by
    have h := aligned_count m q hm (fun _ => true) (by intros; rfl)
    simp [periodTowers] at h
    rw [h]
    push_cast
    dsimp [B]
    ring
  have cnt (q : ℕ) : (((aligned m q).filter (fun v => D v)).card : ℝ) = (2*(q:ℝ))^2 * A := by
    dsimp [A]
    exact_mod_cast aligned_count m q hm D hper
  have hq := Nat.tendsto_div_const_atTop hm.ne'
  have ratio : Tendsto (fun n : ℕ => ((n/m:ℕ):ℝ) / (((n/m:ℕ):ℝ) + 2)) atTop (𝓝 1) :=
    (tendsto_natCast_div_add_atTop (2:ℝ)).comp hq
  have invratio := ratio.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have lower := (ratio.pow 2).mul_const (A/B)
  have upper := (invratio.pow 2).mul_const (A/B)
  simp only [inv_one, one_pow, one_mul] at lower upper
  apply (tendsto_add_atTop_iff_nat 1).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ ?_
  all_goals
    filter_upwards [hq.eventually_ge_atTop 1] with n hn
    let q := n/m
    have hpos : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hn)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hs := window_between_periods m n hm
    have L : (2*(q:ℝ))^2 * A ≤ (((window (n+1)).filter (fun v => D v)).card : ℝ) := by
      rw [← cnt]; exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hs.1)
    have U : (((window (n+1)).filter (fun v => D v)).card : ℝ) ≤ (2*((q:ℝ)+2))^2 * A := by
      rw [show (q:ℝ)+2 = ((q+2:ℕ):ℝ) by norm_num, ← cnt]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hs.2)
    have l : (2*(q:ℝ))^2 * B ≤ ((window (n+1)).card : ℝ) := by
      rw [← full]; exact_mod_cast Finset.card_le_card hs.1
    have u : ((window (n+1)).card : ℝ) ≤ (2*((q:ℝ)+2))^2 * B := by
      rw [show (q:ℝ)+2 = ((q+2:ℕ):ℝ) by norm_num, ← full]
      exact_mod_cast Finset.card_le_card hs.2
    have hw : 0 < ((window (n+1)).card : ℝ) := lt_of_lt_of_le (by positivity) l
  · change ((q:ℝ)/(q+2))^2 * (A/B) ≤ _
    calc
      _ = ((2*(q:ℝ))^2 * A) / ((2*((q:ℝ)+2))^2 * B) := by field_simp
      _ ≤ boxFraction D (n+1) := div_le_div₀ (by positivity) L hw u
  · change _ ≤ (((q:ℝ)/(q+2))⁻¹)^2 * (A/B)
    calc
      boxFraction D (n+1) ≤ ((2*((q:ℝ)+2))^2 * A) / ((2*(q:ℝ))^2 * B) :=
        div_le_div₀ (by positivity) U (by positivity) l
      _ = _ := by rw [inv_div]; field_simp

#print axioms periodic_window_density

def root : Vertex := (0, 0, 0)

/-- The four moves include waiting, so exactly k moves describe distance at most k. -/
def step (v : Vertex) (i : Fin 4) : Vertex :=
  ![v, (v.1, v.2.1, v.2.2 + 1), (v.1, v.2.1, v.2.2 + 3),
    (v.1 + dx v.2.2, v.2.1 + dy v.2.2, v.2.2 + 2)] i

def ball : ℕ → Vertex → Finset Vertex
  | 0, v => {v}
  | k+1, v => (ball k v).biUnion fun w => univ.image (step w)

theorem mem_ball_succ {k : ℕ} {v w : Vertex} :
    w ∈ ball (k+1) v ↔ ∃ u ∈ ball k v, ∃ i, step u i = w := by
  simp [ball]

/-- Walks count only genuine edges. Move zero is the padding used by `ball`. -/
inductive Walk : ℕ → Vertex → Vertex → Prop where
  | nil (v : Vertex) : Walk 0 v v
  | extend {d : ℕ} {v u : Vertex} (w : Walk d v u) (i : Fin 4) (hi : i ≠ 0) :
      Walk (d+1) v (step u i)

private theorem walk_in_own_ball {d : ℕ} {v w : Vertex} (h : Walk d v w) : w ∈ ball d v := by
  induction h with
  | nil => simp [ball]
  | extend h i hi ih => exact mem_ball_succ.mpr ⟨_,ih,i,rfl⟩

private theorem reverse_step (v : Vertex) (i : Fin 4) : ∃ j, step (step v i) j = v := by
  obtain ⟨x,y,p⟩ := v
  fin_cases i
  · exact ⟨0, rfl⟩
  · refine ⟨2, ?_⟩
    fin_cases p <;> simp [step]
  · refine ⟨1, ?_⟩
    fin_cases p <;> simp [step]
  · refine ⟨3, ?_⟩
    fin_cases p <;> simp [step, dx, dy]

private theorem prepend {k : ℕ} {v w : Vertex} (i : Fin 4)
    (h : w ∈ ball k (step v i)) : w ∈ ball (k+1) v := by
  induction k generalizing w with
  | zero =>
    have heq : w = step v i := by simpa [ball] using h
    exact mem_ball_succ.mpr ⟨v, by simp [ball], i, heq.symm⟩
  | succ k ih =>
    obtain ⟨u,hu,j,rfl⟩ := mem_ball_succ.mp h
    exact mem_ball_succ.mpr ⟨u, ih hu, j, rfl⟩

theorem ball_symm {k : ℕ} {v w : Vertex} (h : w ∈ ball k v) : v ∈ ball k w := by
  induction k generalizing v w with
  | zero => simpa [ball, eq_comm] using h
  | succ k ih =>
    obtain ⟨u,hu,i,rfl⟩ := mem_ball_succ.mp h
    obtain ⟨j,hj⟩ := reverse_step u i
    apply prepend j
    simpa [hj] using ih hu

private def rotX (p : Fin 4) (x y : ℤ) : ℤ := ![x,y,-x,-y] p
private def rotY (p : Fin 4) (x y : ℤ) : ℤ := ![y,-x,-y,x] p

/-- Place an offset in the coordinate frame of a port. -/
def place (v w : Vertex) : Vertex :=
  (v.1 + rotX v.2.2 w.1 w.2.1, v.2.1 + rotY v.2.2 w.1 w.2.1, v.2.2 + w.2.2)

set_option maxHeartbeats 1500000 in
private theorem place_step (v w : Vertex) (i : Fin 4) :
    place v (step w i) = step (place v w) i := by
  obtain ⟨x,y,p⟩ := v
  obtain ⟨a,b,q⟩ := w
  fin_cases p <;> fin_cases q <;> fin_cases i <;>
    simp [place, step, rotX, rotY, dx, dy] <;> omega

private theorem place_injective (v : Vertex) : Function.Injective (place v) := by
  obtain ⟨x,y,p⟩ := v
  rintro ⟨a,b,q⟩ ⟨c,d,r⟩ h
  fin_cases p <;> simpa [place, rotX, rotY, and_left_comm, and_assoc, and_comm] using h

private def frame (v : Vertex) : Vertex ↪ Vertex := ⟨place v, place_injective v⟩

private theorem place_root (v : Vertex) : place v root = v := by
  obtain ⟨x,y,p⟩ := v
  fin_cases p <;> simp [place, root, rotX, rotY]

private theorem ball_map (k : ℕ) (v : Vertex) :
    ball k v = (ball k root).map (frame v) := by
  induction k with
  | zero => simp [ball, frame, place_root]
  | succ k ih =>
    ext w
    simp only [mem_ball_succ, ih, Finset.mem_map, frame, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨u,⟨a,ha,rfl⟩,i,rfl⟩
      exact ⟨step a i, ⟨a,ha,i,rfl⟩, place_step v a i⟩
    · rintro ⟨b,⟨a,ha,i,rfl⟩,rfl⟩
      exact ⟨place v a,⟨a,ha,rfl⟩,i,(place_step v a i).symm⟩

theorem ball_card (k : ℕ) (v : Vertex) : (ball k v).card = (ball k root).card := by
  rw [ball_map, card_map]

/-- A tower at distance d lies in t-d of these nested balls if d < t. -/
def reception (D : Vertex → Bool) (t : ℕ) (v : Vertex) : ℕ :=
  ∑ k ∈ range t, ((ball k v).filter fun w => D w).card

def Broadcast (D : Vertex → Bool) (t r : ℕ) := ∀ v, r ≤ reception D t v

private theorem self_ball (k : ℕ) (v : Vertex) : v ∈ ball k v := by
  induction k with
  | zero => simp [ball]
  | succ k ih => exact mem_ball_succ.mpr ⟨v,ih,0,rfl⟩

private theorem balls_mono (v : Vertex) : Monotone fun k => ball k v := by
  apply monotone_nat_of_le_succ
  intro k w hw
  exact mem_ball_succ.mpr ⟨w,hw,0,rfl⟩

theorem mem_ball_iff_walk {k : ℕ} {v w : Vertex} :
    w ∈ ball k v ↔ ∃ d ≤ k, Walk d v w := by
  constructor
  · intro hw
    induction k generalizing w with
    | zero =>
      obtain rfl : w = v := by simpa [ball] using hw
      exact ⟨0,le_rfl,.nil _⟩
    | succ k ih =>
      obtain ⟨u,hu,i,rfl⟩ := mem_ball_succ.mp hw
      obtain ⟨d,hd,path⟩ := ih hu
      by_cases hi : i = 0
      · subst i
        exact ⟨d,by omega,path⟩
      · exact ⟨d+1,by omega,.extend path i hi⟩
  · rintro ⟨d,hd,path⟩
    exact balls_mono v hd (walk_in_own_ball path)

#print axioms mem_ball_iff_walk

/-- The least radius whose ball contains the given vertex. -/
noncomputable def distance (v w : Vertex) : ℕ := by
  classical
  exact if h : ∃ j, w ∈ ball j v then Nat.find h else 0

/-- The layer-count reception agrees with the distance-weighted broadcast signal. -/
theorem reception_eq_weighted_sum (D : Vertex → Bool) (t : ℕ) (v : Vertex) :
    reception D t v = ∑ w ∈ (ball t v).filter (fun w => D w), (t - distance v w) := by
  let S := (ball t v).filter (fun w => D w)
  calc
    reception D t v = ∑ j ∈ range t, ∑ w ∈ S, if w ∈ ball j v then 1 else 0 := by
      apply sum_congr rfl
      intro j hj
      have hsub : ((ball j v).filter (fun w => D w)) ⊆ S :=
        filter_subset_filter _ (balls_mono v (mem_range.mp hj).le)
      rw [card_eq_sum_ite hsub]
      apply sum_congr rfl
      intro w hw
      simp only [mem_filter, (mem_filter.mp hw).2, and_true]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w hw
      have h : ∃ j, w ∈ ball j v := ⟨t,(mem_filter.mp hw).1⟩
      have hd (j : ℕ) : w ∈ ball j v ↔ distance v w ≤ j := by
        rw [distance, dite_eq_left h]
        exact ⟨Nat.find_min' h, fun hj => balls_mono v hj (Nat.find_spec h)⟩
      rw [sum_boole]
      have he : (range t).filter (fun j => w ∈ ball j v) = Ico (distance v w) t := by
        ext j
        simp [hd, and_comm]
      rw [he, Nat.card_Ico, Nat.cast_id]

#print axioms reception_eq_weighted_sum

private theorem heard {D : Vertex → Bool} {k : ℕ} (hD : Broadcast D (k+1) 1) (v : Vertex) :
    ∃ w ∈ ball k v, D w = true := by
  by_contra! h
  have z : reception D (k+1) v = 0 := by
    apply sum_eq_zero
    intro j hj
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hw, ht⟩ := mem_filter.mp hw
    have hjk : j ≤ k := by have := mem_range.mp hj; omega
    simp [h w (balls_mono v hjk hw)] at ht
  have := hD v
  omega

private theorem step_in_box {n : ℕ} {v : Vertex} (hv : v ∈ box n) (i : Fin 4) :
    step v i ∈ box (n+1) := by
  obtain ⟨x,y,p⟩ := v
  obtain ⟨hx,hx',hy,hy'⟩ := mem_box.mp hv
  dsimp only at hx hx' hy hy'
  fin_cases i <;> fin_cases p <;>
    simp [step,dx,dy,mem_box] <;> omega

private theorem ball_in_box (k : ℕ) {n : ℕ} {v w : Vertex} (hv : v ∈ box n)
    (hw : w ∈ ball k v) : w ∈ box (n+k) := by
  induction k generalizing w with
  | zero =>
    have : w = v := by simpa [ball] using hw
    simpa [this] using hv
  | succ k ih =>
    obtain ⟨u,hu,i,rfl⟩ := mem_ball_succ.mp hw
    exact step_in_box (ih hu) i

/-- All core receivers are covered by the towers inside the larger edge window. -/
theorem boundary_count (k n : ℕ) (D : Vertex → Bool) (hD : Broadcast D (k+1) 1) :
    (box n).card ≤ ((window (n+k+1)).filter (fun v => D v)).card * (ball k root).card := by
  let S := (window (n+k+1)).filter (fun v => D v)
  have cover : box n ⊆ S.biUnion (ball k) := by
    intro v hv
    obtain ⟨w,hw,hT⟩ := heard hD v
    exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨box_subset_window_succ _ (ball_in_box k hv hw),
      hT⟩, ball_symm hw⟩
  exact (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ fun v _ => (ball_card k v).le)

#print axioms boundary_count

private theorem box_card (n : ℕ) : (box n).card = (2*n+1)^2 * 4 := by
  simp only [box, card_product, Int.card_Icc, card_univ, Fintype.card_fin]
  rw [show ((n:ℤ)+1 - -(n:ℤ)).toNat = 2*n+1 by omega]
  ring

private theorem fraction_le_one (D : Vertex → Bool) (n : ℕ) : boxFraction D n ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast card_le_card (filter_subset _ _)

private theorem shifted_fraction_bound (k n : ℕ) (D : Vertex → Bool)
    (hD : Broadcast D (k+1) 1) :
    ((n:ℝ) / (n + (k+2:ℝ)))^2 * (1 / ((ball k root).card : ℝ)) ≤
      boxFraction D (n+k+1) := by
  let b : ℝ := (ball k root).card
  have hb : 0 < b := by
    dsimp [b]
    exact_mod_cast card_pos.mpr ⟨root, self_ball k root⟩
  have hc := boundary_count k n D hD
  rw [box_card] at hc
  have hcore : 16*(n:ℝ)^2 ≤ (((window (n+k+1)).filter (fun v => D v)).card : ℝ)*b := by
    dsimp [b]
    have h' : ((2*(n:ℝ)+1)^2)*4 ≤
        (((window (n+k+1)).filter (fun v => D v)).card : ℝ)*((ball k root).card : ℝ) := by
      exact_mod_cast hc
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hw : 0 < ((window (n+k+1)).card : ℝ) := by
    have hbox : root ∈ box (n+k) := by simp [mem_box,root]; positivity
    exact_mod_cast card_pos.mpr ⟨root, box_subset_window_succ _ hbox⟩
  have hsize : ((window (n+k+1)).card : ℝ) ≤ 16*((n:ℝ)+(k+2:ℝ))^2 := by
    have hh := card_le_card (window_subset_box (n+k+1))
    rw [box_card] at hh
    have h' : ((window (n+k+1)).card : ℝ) ≤ (2*((n:ℝ)+k+1)+1)^2*4 := by exact_mod_cast hh
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  change _ ≤ _ / _
  calc
    _ = (16*(n:ℝ)^2 / b) / (16*((n:ℝ)+(k+2:ℝ))^2) := by
      change ((n:ℝ) / (n + (k+2:ℝ)))^2 * (1/b) = _
      have hd : 0 < (n:ℝ) + (k+2:ℝ) := by positivity
      field_simp
    _ ≤ _ := div_le_div₀ (by positivity) ((div_le_iff₀ hb).mpr hcore) hw hsize

/-- Lower density also covers sets for which the ordinary density does not exist. -/
theorem aperiodic_lower_density (k : ℕ) (D : Vertex → Bool) (hD : Broadcast D (k+1) 1)
    (v : Vertex) : 1 / ((ball k v).card : ℝ) ≤ liminf (boxFraction D) atTop := by
  rw [ball_card]
  let g := fun n : ℕ => ((n:ℝ) / (n + (k+2:ℝ)))^2 * (1 / ((ball k root).card : ℝ))
  have hg : Tendsto g atTop (𝓝 (1 / ((ball k root).card : ℝ))) := by
    simpa [g] using ((tendsto_natCast_div_add_atTop (k+2:ℝ)).pow 2).mul_const
      (1 / ((ball k root).card : ℝ))
  have ht := hg.comp (tendsto_sub_atTop_nat (k+1))
  rw [← ht.liminf_eq]
  apply liminf_le_liminf
  · filter_upwards [eventually_ge_atTop (k+1)] with m hm
    have h := shifted_fraction_bound k (m-(k+1)) D hD
    simpa [Function.comp_def, g, show m-(k+1)+k+1 = m by omega] using h
  · exact ht.isBoundedUnder_ge
  · exact isCoboundedUnder_ge_of_eventually_le _ (.of_forall (fraction_le_one D))

#print axioms aperiodic_lower_density

/-- Infimum of the real limits attained by admissible broadcasts in the specified windows. -/
noncomputable def optimalDensity (t r : ℕ) : ℝ :=
  sInf {d | ∃ D : Vertex → Bool, Broadcast D t r ∧ Tendsto (boxFraction D) atTop (𝓝 d)}

theorem optimalDensity_eq_minimum {t r : ℕ} {d : ℝ} (h : IsLeast
    {z : ℝ | ∃ D : Vertex → Bool, Broadcast D t r ∧ Tendsto (boxFraction D) atTop (𝓝 z)} d) :
    optimalDensity t r = d := h.csInf_eq

private theorem density_nonnegative (D : Vertex → Bool) {d : ℝ}
    (hd : Tendsto (boxFraction D) atTop (𝓝 d)) : 0 ≤ d := by
  apply ge_of_tendsto hd
  exact .of_forall fun n => by unfold boxFraction; positivity

private theorem optimal_le {t r : ℕ} {d : ℝ} {D : Vertex → Bool} (hD : Broadcast D t r)
    (hd : Tendsto (boxFraction D) atTop (𝓝 d)) : optimalDensity t r ≤ d := by
  unfold optimalDensity
  apply csInf_le
  · exact ⟨0, fun z ⟨D',_,hz⟩ => density_nonnegative D' hz⟩
  · exact ⟨D,hD,hd⟩

private theorem full_broadcast (k : ℕ) : Broadcast (fun _ => true) (k+1) 1 := by
  intro v
  calc
    1 = ((ball 0 v).filter fun _ => true = true).card := by simp [ball]
    _ ≤ reception (fun _ => true) (k+1) v :=
      single_le_sum (f := fun j => ((ball j v).filter fun _ => true = true).card)
        (fun _ _ => Nat.zero_le _) (by simp)

private theorem nonempty_densities (k : ℕ) :
    ({d : ℝ | ∃ D : Vertex → Bool, Broadcast D (k+1) 1 ∧ Tendsto (boxFraction D) atTop (𝓝 d)}).Nonempty := by
  exact ⟨_, fun _ => true,full_broadcast k,periodic_window_density 1 (by decide) _ (by intros; rfl)⟩

/-- The all-strength unit-demand conjecture, for any chosen center of the tower ball. -/
theorem conjecture_6_2 (t : ℕ) (ht : 2 ≤ t) (v : Vertex) :
    1 / ((ball (t-1) v).card : ℝ) ≤ optimalDensity t 1 := by
  obtain ⟨k,rfl⟩ : ∃ k, t = k+1 := ⟨t-1, by omega⟩
  apply le_csInf (nonempty_densities k)
  rintro d ⟨D,hD,hd⟩
  simpa [hd.liminf_eq] using aperiodic_lower_density k D hD v

#print axioms optimalDensity_eq_minimum
#print axioms conjecture_6_2

def period (a : Fin 4) : ℕ := ![4,5,2,7] a

/-- Four periodic broadcasts in increasing order of demand. -/
def towers (a : Fin 4) (v : Vertex) : Bool :=
  let x := v.1
  let y := v.2.1
  let p := v.2.2
  ![decide ((x - 2*y) % 4 = 0 ∧ p = 0),
    decide (((x-y) % 5 = 0 ∧ p = 0) ∨ ((x-y) % 5 = 2 ∧ p = 1)),
    decide ((x % 2 = 0 ∧ y % 2 = 0 ∧ p = 0) ∨ (x % 2 = 1 ∧ y % 2 = 1 ∧ p = 1)),
    decide (((x-2*y) % 7 = 0 ∧ p = 0) ∨ ((x-2*y) % 7 = 1 ∧ p = 1) ∨
      ((x-2*y) % 7 = 3 ∧ p = 3) ∨ ((x-2*y) % 7 = 4 ∧ p = 2))] a

private def localReception (D : Vertex → Bool) (v : Vertex) : ℕ :=
  ∑ k ∈ range 4, ((ball k root).filter fun w => D (place v w)).card

private theorem reception_local (D : Vertex → Bool) (v : Vertex) :
    reception D 4 v = localReception D v := by
  apply sum_congr rfl
  intro k hk
  rw [ball_map, filter_map, card_map]
  rfl

private theorem period_pos (a : Fin 4) : 0 < period a := by fin_cases a <;> decide

private theorem towers_mod (a : Fin 4) (x y b c : ℤ) (p : Fin 4) :
    towers a (x+b,y+c,p) =
      towers a (x % (period a : ℤ) + b, y % (period a : ℤ) + c, p) := by
  have hx (m : ℤ) : x % m + b ≡ x + b [ZMOD m] := (Int.mod_modEq x m).add_right b
  have hy (m : ℤ) : y % m + c ≡ y + c [ZMOD m] := (Int.mod_modEq y m).add_right c
  have h2 (m : ℤ) : (x%m+b-2*(y%m+c))%m = (x+b-2*(y+c))%m :=
    (hx m).sub ((hy m).mul_left 2)
  have h1 : (x%5+b-(y%5+c))%5 = (x+b-(y+c))%5 := (hx 5).sub (hy 5)
  have ex : (x%2+b)%2 = (x+b)%2 := hx 2
  have ey : (y%2+c)%2 = (y+c)%2 := hy 2
  fin_cases a <;> simp [towers,period,h2,h1,ex,ey]

private def slope (a : Fin 4) : ℤ := ![2,1,0,2] a
private def rows (a : Fin 4) : ℕ := ![1,1,2,1] a
private theorem rows_pos (a : Fin 4) : 0 < rows a := by fin_cases a <;> decide

private theorem towers_canonical (a : Fin 4) (x y b c : ℤ) (p : Fin 4) :
    towers a (x+b,y+c,p) = towers a
      ((x-slope a*y) % (period a : ℤ) + b, y % (rows a : ℤ) + c, p) := by
  have h2 (m : ℤ) : ((x-2*y)%m+b-2*c)%m = (x+b-2*(y+c))%m := calc
    _ = (x-2*y+b-2*c)%m := ((Int.mod_modEq (x-2*y) m).add_right b).sub_right (2*c)
    _ = _ := by congr 1; ring
  have h1 : ((x-y)%5+b-c)%5 = (x+b-(y+c))%5 := calc
    _ = (x-y+b-c)%5 := ((Int.mod_modEq (x-y) 5).add_right b).sub_right c
    _ = _ := by congr 1; ring
  have ex : (x%2+b)%2 = (x+b)%2 := (Int.mod_modEq x 2).add_right b
  have ey : (y%2+c)%2 = (y+c)%2 := (Int.mod_modEq y 2).add_right c
  fin_cases a <;> simp [slope,rows,period,towers,h2,h1,ex,ey]

private theorem local_reduce (a : Fin 4) (x y : ℤ) (p : Fin 4) :
    localReception (towers a) (x,y,p) =
      localReception (towers a) ((x-slope a*y) % (period a : ℤ), y % (rows a : ℤ), p) := by
  apply sum_congr rfl
  intro k hk
  congr 1
  apply filter_congr
  intro w hw
  rw [show towers a (place (x,y,p) w) = towers a (place
    ((x-slope a*y) % (period a : ℤ), y % (rows a : ℤ), p) w) from
      towers_canonical a x y _ _ _]

private def representative (m : ℕ) (hm : 0 < m) (x : ℤ) : Fin m :=
  ⟨(x % (m:ℤ)).toNat, by
    have h : (0:ℤ) < m := by exact_mod_cast hm
    have := Int.emod_nonneg x h.ne'
    have := Int.emod_lt_of_pos x h
    omega⟩

private theorem representative_val (m : ℕ) (hm : 0 < m) (x : ℤ) :
    (((representative m hm x : Fin m) : ℕ) : ℤ) = x % (m:ℤ) := by
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by exact_mod_cast hm.ne')

private def residue (a : Fin 4) (x y : ℤ) : ℕ :=
  (![(x-2*y)%4,(x-y)%5,x%2+2*(y%2),(x-2*y)%7] a).toNat

private def digits (a : Fin 4) : List ℕ :=
  ![[4,3,2,3, 1,1,1,2, 2,2,3,2, 1,2,1,1],
    [4,3,2,4, 2,2,3,3, 3,4,4,2, 4,3,2,4, 3,4,4,2],
    [5,3,3,3, 4,4,4,4, 4,4,5,5, 3,5,3,3],
    [4,4,4,4, 4,5,6,5, 5,4,5,4, 6,5,4,5, 4,4,4,4, 4,4,4,5, 4,5,4,4]] a

def tableReception (a : Fin 4) (v : Vertex) : ℕ :=
  ((digits a)[4 * residue a v.1 v.2.1 + v.2.2.val]?).getD 0

/-- Offsets in nondecreasing distance from the north port of the origin. -/
private def offsets : List Vertex := [
  (0,0,0),
  (0,0,1), (0,0,3), (0,1,2),
  (0,0,2), (1,0,3), (-1,0,1), (0,1,3), (0,1,1),
  (0,-1,0), (1,0,0), (1,0,2), (-1,0,2), (-1,0,0), (0,1,0), (-1,1,1), (1,1,3)]

private def storedBall (k : ℕ) : Finset Vertex :=
  let n := ([1,4,9,17][k]?).getD 0
  ⟨offsets.take n, (List.take_sublist n offsets).nodup (by decide : offsets.Nodup)⟩

private theorem stored_balls_correct : ∀ k : Fin 4, ball k.val root = storedBall k.val := by
  decide +kernel

private def storedReception (D : Vertex → Bool) (v : Vertex) : ℕ :=
  ∑ k ∈ range 4, ((storedBall k).filter fun w => D (place v w)).card

private theorem local_eq_stored (D : Vertex → Bool) (v : Vertex) :
    localReception D v = storedReception D v := by
  apply sum_congr rfl
  intro k hk
  rw [stored_balls_correct ⟨k, mem_range.mp hk⟩]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem finite_receptions (a : Fin 4) :
    ∀ (i : Fin (period a)) (j : Fin (rows a)) (p : Fin 4),
      let v : Vertex := ((i:ℕ), (j:ℕ), p)
      localReception (towers a) v = tableReception a v ∧ a.val+1 ≤ tableReception a v := by
  simp_rw [local_eq_stored]
  fin_cases a <;> decide +kernel

/-- Exact reception at every vertex of each of the four infinite periodic patterns. -/
theorem periodic_reception (a : Fin 4) (v : Vertex) :
    reception (towers a) 4 v = tableReception a v ∧ a.val+1 ≤ tableReception a v := by
  obtain ⟨x,y,p⟩ := v
  rw [reception_local, local_reduce]
  have h := finite_receptions a (representative _ (period_pos a) (x-slope a*y))
    (representative _ (rows_pos a) y) p
  dsimp only at h
  simp only [representative_val] at h
  have hr : residue a ((x-slope a*y) % (period a : ℤ)) (y % (rows a : ℤ)) =
      residue a x y := by fin_cases a <;> simp [residue,period,slope,rows]
  simpa only [tableReception, hr] using h

theorem periodic_broadcast (a : Fin 4) : Broadcast (towers a) 4 (a.val+1) := by
  intro v
  obtain ⟨h,hle⟩ := periodic_reception a v
  rw [h]
  exact hle

def denominator (a : Fin 4) : ℕ := ![16,10,8,7] a

private theorem period_counts (a : Fin 4) :
    (periodTowers (period a) (towers a)).card = ![4,10,2,28] a := by
  fin_cases a <;> decide +kernel

/-- Ordinary limiting densities of the four explicit infinite broadcasts. -/
theorem periodic_densities (a : Fin 4) :
    Tendsto (boxFraction (towers a)) atTop (𝓝 (1 / (denominator a : ℝ))) := by
  have hp : ∀ (u v : ℤ) (i j : Fin (period a)) (p : Fin 4),
      towers a ((period a : ℤ)*u+(i:ℕ),(period a : ℤ)*v+(j:ℕ),p) =
        towers a ((i:ℕ),(j:ℕ),p) := by
    intro u v i j p
    rw [towers_mod a ((period a : ℤ)*u) ((period a : ℤ)*v)]
    simp
  have h := periodic_window_density _ (period_pos a) _ hp
  rw [period_counts] at h
  convert h using 2
  fin_cases a <;> norm_num [denominator,period]

theorem periodic_upper_bounds (a : Fin 4) :
    optimalDensity 4 (a.val+1) ≤ 1 / (denominator a : ℝ) :=
  optimal_le (periodic_broadcast a) (periodic_densities a)

theorem conjecture_4_10 :
    optimalDensity 4 2 < 9/80 ∧ optimalDensity 4 3 < 1/7 ∧ optimalDensity 4 4 < 1/6 := by
  exact ⟨lt_of_le_of_lt (periodic_upper_bounds 1) (by norm_num [denominator]),
    lt_of_le_of_lt (periodic_upper_bounds 2) (by norm_num [denominator]),
    lt_of_le_of_lt (periodic_upper_bounds 3) (by norm_num [denominator])⟩

/-- At strength four the radius-three ball has seventeen vertices. -/
theorem strength_four_unit_interval :
    1/17 ≤ optimalDensity 4 1 ∧ optimalDensity 4 1 ≤ 1/16 := by
  have h := conjecture_6_2 4 (by decide) root
  have hc : (ball (4-1) root).card = 17 := by decide +kernel
  rw [hc] at h
  exact ⟨h,periodic_upper_bounds 0⟩

#print axioms strength_four_unit_interval
#print axioms periodic_reception
#print axioms periodic_broadcast
#print axioms periodic_densities
#print axioms periodic_upper_bounds
#print axioms conjecture_4_10

end CervantesHarrisBroadcast
