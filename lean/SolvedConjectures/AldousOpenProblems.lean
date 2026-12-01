import Mathlib

/-!
# A moving target and two Metropolis spectra

The eleven-vertex example uses the rate-one continuization of simple random walk.
The fixed-start and stationary-start optimization problems have different values.
The complete graph and the twelve-cycle use the reciprocal spectral gap.
-/

/-! ## The graph and all static hitting times -/

namespace CatMouse

abbrev V := Fin 11

/-- Neighbor lists of the two cliques, cross edge, and corridor. -/
def neighbors : V → List V :=
  ![[1, 2, 3, 4, 8], [0, 2, 3], [0, 1, 3], [0, 1, 2], [0, 5, 6, 7], [4, 6, 7, 10], [4, 5, 7], [4, 5, 6], [0, 9], [8, 10], [5, 9]]

def degree (x : V) : ℕ := (neighbors x).length

/-- Uniform jump to a neighbor, with one time unit of mean holding time. -/
def P (x y : V) : ℚ := if y ∈ neighbors x then 1 / degree x else 0

def stationary (x : V) : ℚ := degree x / 34

/-- Hitting-time certificate indexed first by the target and then by the start. -/
def H : V → V → ℚ :=
  ![![0, 3, 3, 3, 13, 16, 16, 16, 7, 12, 15],
    ![14, 0, 17/2, 17/2, 27, 30, 30, 30, 21, 26, 29],
    ![14, 17/2, 0, 17/2, 27, 30, 30, 30, 21, 26, 29],
    ![14, 17/2, 17/2, 0, 27, 30, 30, 30, 21, 26, 29],
    ![163/11, 196/11, 196/11, 196/11, 0, 67/11, 50/11, 50/11, 172/11, 159/11, 124/11],
    ![232/11, 265/11, 265/11, 265/11, 103/11, 0, 68/11, 68/11, 207/11, 160/11, 91/11],
    ![1115/44, 1247/44, 1247/44, 1247/44, 531/44, 459/44, 0, 17/2, 1083/44, 963/44, 755/44],
    ![1115/44, 1247/44, 1247/44, 1247/44, 531/44, 459/44, 17/2, 0, 1083/44, 963/44, 755/44],
    ![229/11, 262/11, 262/11, 262/11, 304/11, 303/11, 320/11, 320/11, 0, 123/11, 224/11],
    ![344/11, 377/11, 377/11, 377/11, 351/11, 316/11, 350/11, 350/11, 183/11, 0, 169/11],
    ![345/11, 378/11, 378/11, 378/11, 284/11, 215/11, 266/11, 266/11, 252/11, 137/11, 0]]

/-- Rate-one first-step equations, including immediate capture at the target. -/
def firstStep (a : V) (f : V → ℝ) : Prop :=
  ∀ x, f x = if x = a then 0 else 1 + ∑ y, (P x y : ℝ) * f y

section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem simple_undirected :
    (∀ x : V, x ∉ neighbors x ∧ (neighbors x).Nodup) ∧
    (∀ x y : V, y ∈ neighbors x ↔ x ∈ neighbors y) := by decide +kernel

theorem legal_move : (9 : V) ∈ neighbors 10 := by decide +kernel

private theorem kernel_data :
    (∀ x y : V, 0 ≤ P x y) ∧ (∀ x : V, ∑ y, P x y = 1) ∧
    (∀ x : V, 0 < stationary x) ∧ (∑ x, stationary x = 1) ∧
    (∀ x y : V, stationary x * P x y = stationary y * P y x) := by decide +kernel

theorem P_nonneg (x y : V) : 0 ≤ P x y := kernel_data.1 x y
theorem P_sum (x : V) : ∑ y, P x y = 1 := kernel_data.2.1 x
theorem stationary_pos (x : V) : 0 < stationary x := kernel_data.2.2.1 x
theorem stationary_sum : ∑ x, stationary x = 1 := kernel_data.2.2.2.1
theorem detailed_balance (x y : V) : stationary x * P x y = stationary y * P y x :=
  kernel_data.2.2.2.2 x y
theorem invariant (y : V) : ∑ x, stationary x * P x y = stationary y := by
  simp_rw [detailed_balance _ y]
  rw [← Finset.mul_sum, P_sum, mul_one]

private theorem H_data :
    (∀ a x : V, H a x = if x = a then 0 else 1 + ∑ y, P x y * H a y) ∧
    (∀ a x : V, 0 ≤ H a x ∧ H a x ≤ 378 / 11) := by decide +kernel

theorem H_nonneg (a x : V) : 0 ≤ H a x := (H_data.2 a x).1
theorem H_le_max (a x : V) : H a x ≤ 378 / 11 := (H_data.2 a x).2
theorem H_attains_max : H 10 1 = 378 / 11 := by decide +kernel

theorem H_firstStep (a : V) : firstStep a (fun x => (H a x : ℝ)) := by
  intro x
  have h := H_data.1 a x
  dsimp only
  split_ifs at h ⊢ <;> exact_mod_cast h

/-- The positive barrier 1 + H drops by one in conditional mean away from capture. -/
private theorem firstStep_le (a : V) (f g : V → ℝ)
    (hf : firstStep a f) (hg : firstStep a g) (x : V) : f x ≤ g x := by
  let w (i : V) : ℝ := 1 + H a i
  have hw (i : V) : 0 < w i := by
    have h : (0 : ℝ) ≤ H a i := by exact_mod_cast H_nonneg a i
    dsimp [w]
    linarith
  obtain ⟨j, hj⟩ := Finite.exists_max (fun i => (f i - g i) / w i)
  let c := (f j - g j) / w j
  have bound (i : V) : f i - g i ≤ c * w i := (div_le_iff₀ (hw i)).mp (hj i)
  have equality : f j - g j = c * w j := by simp [c, ne_of_gt (hw j)]
  by_contra! hx
  have hc : 0 < c := by
    by_contra! hn
    have := (bound x).trans (mul_nonpos_of_nonpos_of_nonneg hn (hw x).le)
    linarith
  by_cases he : j = a
  · rw [hf j, hg j, ite_eq_left he, ite_eq_left he, sub_self] at equality
    exact (mul_pos hc (hw j)).ne equality
  · have hav : ∑ i, (P j i : ℝ) * w i = w j - 1 := by
      have hr := H_firstStep a j
      simp only [ite_eq_right he] at hr
      have hs : (∑ i, (P j i : ℝ)) = 1 := by exact_mod_cast P_sum j
      dsimp only [w]
      simp_rw [mul_add, mul_one]
      rw [Finset.sum_add_distrib, hs]
      linarith
    have hdiff : f j - g j = ∑ i, (P j i : ℝ) * (f i - g i) := by
      rw [hf j, hg j]
      simp only [ite_eq_right he]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    have hs : f j - g j ≤ c * (w j - 1) := calc
      _ = _ := hdiff
      _ ≤ ∑ i, (P j i : ℝ) * (c * w i) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (bound i) (by exact_mod_cast P_nonneg j i)
      _ = c * (w j - 1) := by
        rw [← hav, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring
    nlinarith

theorem firstStep_unique (a : V) (f : V → ℝ) (hf : firstStep a f) :
    f = fun x => (H a x : ℝ) := by
  funext x
  exact le_antisymm (firstStep_le a _ _ hf (H_firstStep a) x)
    (firstStep_le a _ _ (H_firstStep a) hf x)

/-- All walks in this graph can be joined through vertex zero. -/
theorem connected (x y : V) : Relation.ReflTransGen (fun i j => j ∈ neighbors i) x y := by
  let R := fun i j : V => j ∈ neighbors i
  have fromZero : ∀ i : V, Relation.ReflTransGen R 0 i := by
    intro i
    have edge (i j : V) (hi : Relation.ReflTransGen R 0 i) (hj : j ∈ neighbors i) :
        Relation.ReflTransGen R 0 j := hi.tail hj
    have h0 : Relation.ReflTransGen R 0 0 := .refl
    have h4 := edge 0 4 h0 (by decide)
    have h5 := edge 4 5 h4 (by decide)
    have h8 := edge 0 8 h0 (by decide)
    fin_cases i
    · exact h0
    · exact edge 0 1 h0 (by decide)
    · exact edge 0 2 h0 (by decide)
    · exact edge 0 3 h0 (by decide)
    · exact h4
    · exact h5
    · exact edge 4 6 h4 (by decide)
    · exact edge 4 7 h4 (by decide)
    · exact h8
    · exact edge 8 9 h8 (by decide)
    · exact edge 5 10 h5 (by decide)
  have toZero : ∀ i : V, Relation.ReflTransGen R 0 i → Relation.ReflTransGen R i 0 := by
    intro i h
    induction h with
    | refl => exact .refl
    | tail h e ih => exact ih.head ((simple_undirected.2 _ _).mp e)
  exact (toZero x (fromZero x)).trans (fromZero y)


end

end CatMouse

namespace CatMouse

open Finset Filter Topology

/-- Probability of avoiding the target through step n, counting the starting point. -/
noncomputable def survives (a : V) : ℕ → V → ℝ
  | 0, x => if x = a then 0 else 1
  | n + 1, x => if x = a then 0 else ∑ y, (P x y : ℝ) * survives a n y

theorem survives_nonneg (a : V) (n : ℕ) (x : V) : 0 ≤ survives a n x := by
  induction n generalizing x with
  | zero => simp [survives]; split <;> norm_num
  | succ n ih =>
    simp only [survives]
    split
    · rfl
    · exact sum_nonneg fun y _ => mul_nonneg (by exact_mod_cast P_nonneg x y) (ih y)

/-- Expected number of jumps before capture, truncated at n jumps. -/
noncomputable def cappedMean (a : V) (n : ℕ) (x : V) : ℝ :=
  ∑ k ∈ range n, survives a k x

theorem cappedMean_succ (a : V) (n : ℕ) (x : V) :
    cappedMean a (n+1) x = if x = a then 0 else 1 + ∑ y, (P x y : ℝ) * cappedMean a n y := by
  induction n generalizing x with
  | zero => simp [cappedMean, survives]
  | succ n ih =>
    have addLast (x : V) (n : ℕ) :
        cappedMean a (n+1) x = cappedMean a n x + survives a n x := sum_range_succ _ _
    rw [addLast, ih]
    by_cases h : x = a
    · simp [h, survives]
    · simp only [h, ite_false, survives]
      simp_rw [addLast _ n, mul_add, sum_add_distrib]
      ring

theorem cappedMean_bound (a : V) (n : ℕ) (x : V) : cappedMean a n x ≤ H a x := by
  induction n generalizing x with
  | zero => simpa [cappedMean] using (show (0 : ℝ) ≤ H a x by exact_mod_cast H_nonneg a x)
  | succ n ih =>
    have hh := H_firstStep a x
    dsimp only at hh
    rw [cappedMean_succ, hh]
    split
    · rfl
    · exact add_le_add_right (sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (ih y) (by exact_mod_cast P_nonneg x y)) _

/-- The full tail sum equals the first-step solution at every target and start. -/
theorem static_mean_hasSum (a x : V) : HasSum (fun k => survives a k x) (H a x : ℝ) := by
  let L (y : V) := ⨆ n, cappedMean a n y
  have hlim (y : V) : Tendsto (fun n => cappedMean a n y) atTop (𝓝 (L y)) := by
    apply tendsto_atTop_ciSup
    · apply monotone_nat_of_le_succ
      intro n
      simp only [cappedMean, sum_range_succ]
      exact le_add_of_nonneg_right (survives_nonneg _ _ _)
    · exact ⟨(H a y : ℝ), by rintro _ ⟨n, rfl⟩; exact cappedMean_bound a n y⟩
  have hL : firstStep a L := by
    intro y
    have hs : Tendsto (fun n : ℕ => cappedMean a (n+1) y) atTop (𝓝 (L y)) :=
      (hlim y).comp (tendsto_add_atTop_nat 1)
    simp only [cappedMean_succ] at hs
    by_cases h : y = a
    · simp only [h, ite_true] at hs ⊢
      exact tendsto_nhds_unique hs tendsto_const_nhds
    · simp only [h, ite_false] at hs ⊢
      exact tendsto_nhds_unique hs (tendsto_const_nhds.add
        (tendsto_finsetSum univ fun j _ => (hlim j).const_mul _))
  have e := congrFun (firstStep_unique a L hL) x
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun k => survives_nonneg a k x) _).mpr (e ▸ hlim x)

theorem static_mean (a x : V) : (∑' k, survives a k x) = (H a x : ℝ) :=
  (static_mean_hasSum a x).tsum_eq


end CatMouse

/-! ## Static capture with a rate-one clock -/

namespace CatMouse
open MeasureTheory Set
/-- Against the rate-one clock, the integral of each Poisson count probability
over all positive times equals one by Euler's gamma integral. The integrated
survival probability therefore equals the embedded chain's survival sum. -/
theorem static_survival_integral (a i : V) : (H a i : ℝ) =
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * ∑' k : ℕ, t^k/k.factorial * survives a k i := by
  let F (k : ℕ) (t : ℝ) := (Real.exp (-t)*t^k) * (survives a k i / k.factorial)
  have hbase (k : ℕ) : IntegrableOn (fun t : ℝ => Real.exp (-t)*t^k) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (show 0 < (k : ℝ)+1 by positivity)
  have hF (k : ℕ) : Integrable (F k) (volume.restrict (Ioi 0)) :=
    (hbase k).mul_const _
  have hval (k : ℕ) : (∫ t in Ioi 0, F k t) = survives a k i := by
    have hg := (Real.Gamma_eq_integral (show 0 < (k : ℝ)+1 by positivity)).symm
    simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at hg
    simp only [F, integral_mul_const, hg]
    field_simp
  have hnorm (k : ℕ) : (∫ t in Ioi 0, ‖F k t‖) = survives a k i := by
    rw [← hval]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    have hs := survives_nonneg a k i
    exact Real.norm_of_nonneg (by dsimp [F]; positivity)
  have habs : Summable (fun k => ∫ t in Ioi 0, ‖F k t‖) := by
    simpa only [hnorm] using (static_mean_hasSum a i).summable
  rw [← static_mean a i, ← funext hval, integral_tsum_of_summable_integral_norm hF habs]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by dsimp [F]; ring

end CatMouse

/-! ## The killed chain and the Poisson sign certificate -/

namespace CatMouse
open Finset
section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Remove outcomes already captured at vertex 10. -/
def alive (f : V → ℚ) (x : V) : ℚ := if x = 10 then 0 else f x

/-- Backward transition on payoffs which vanish at the absorbing vertex. -/
def killed (f : V → ℚ) : V → ℚ := alive fun x => ∑ y, P x y * f y

/-- The payoff after exactly k jumps without capture at 10. -/
def payoff (f : V → ℚ) : ℕ → V → ℚ
  | 0 => alive f
  | k + 1 => killed (payoff f k)

private theorem killed_mono {f g : V → ℚ} (h : ∀ i, f i ≤ g i) (x : V) :
    killed f x ≤ killed g x := by
  unfold killed alive
  split
  · rfl
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P_nonneg x i)

private theorem killed_sub (f g : V → ℚ) :
    killed (fun i => f i - g i) = fun i => killed f i - killed g i := by
  funext x
  simp [killed, alive, mul_sub, sum_sub_distrib]
  split <;> simp

private theorem payoff_sub (f g : V → ℚ) (k : ℕ) :
    payoff (fun i => f i - g i) k = fun i => payoff f k i - payoff g k i := by
  induction k with
  | zero => funext i; simp [payoff, alive]; split <;> simp
  | succ k h => rw [payoff, h, killed_sub]; rfl

private theorem payoff_abs_le (f : V → ℚ) {B : ℚ} (hB : 0 ≤ B)
    (h : ∀ i, |f i| ≤ B) (k : ℕ) (x : V) : |payoff f k x| ≤ B := by
  induction k generalizing x with
  | zero =>
    simp only [payoff, alive]
    split
    · simpa using hB
    · exact h x
  | succ k ih =>
    simp only [payoff, killed, alive]
    split
    · simpa using hB
    · calc
        |∑ y, P x y * payoff f k y| ≤ ∑ y, |P x y * payoff f k y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y, P x y * B := by
          apply sum_le_sum
          intro i _
          rw [abs_mul, abs_of_nonneg (P_nonneg x i)]
          exact mul_le_mul_of_nonneg_left (ih i) (P_nonneg x i)
        _ = B := by rw [← sum_mul, P_sum, one_mul]

/-- Difference of the two possible continuation hitting times. -/
def switchGain (i : V) : ℚ := H 9 i - H 10 i

/-- Exact backward iterates for the short sign certificate. -/
def differences : Fin 8 → V → ℚ :=
  ![![(-1/11), (-1/11), (-1/11), (-1/11), 67/11, 101/11, 84/11, 84/11, (-69/11), (-137/11), 0],
    ![(-1/11), (-1/11), (-1/11), (-1/11), 67/11, 235/44, 84/11, 84/11, (-69/11), (-69/22), 0],
    ![(-1/11), (-1/11), (-1/11), (-1/11), 903/176, 235/44, 839/132, 839/132, (-71/44), (-69/22), 0],
    ![571/880, (-1/11), (-1/11), (-1/11), 2371/528, 9421/2112, 8885/1584, 8885/1584, (-71/44), (-71/88), 0],
    ![25/48, 137/880, 137/880, 137/880, 517271/126720, 24883/6336, 92255/19008, 92255/19008, (-139/1760), (-71/88), 0],
    ![566447/633600, 2197/7920, 2197/7920, 2197/7920, 269059/76032, 5242013/1520640, 4889893/1140480, 4889893/1140480, (-151/1056), (-139/3520), 0],
    ![1607303/1900800, 305989/633600, 305989/633600, 305989/633600, 294618007/91238400, 13815671/4561920, 51429151/13685760, 51429151/13685760, 541427/1267200, (-151/2112), 0],
    ![465787999/456192000, 3443237/5702400, 3443237/5702400, 3443237/5702400, 779389483/273715200, 2941020061/1094860800, 2741377301/821145600, 2741377301/821145600, 1471403/3801600, 541427/2534400, 0]]

private theorem differences_zero : ∀ i, payoff switchGain 0 i = differences 0 i := by decide +kernel
private theorem differences_step : ∀ k : Fin 7, ∀ i,
    killed (differences k.castSucc) i = differences k.succ i := by decide +kernel

private theorem differences_correct (k : Fin 8) :
    payoff switchGain k.val = differences k := by
  induction k using Fin.induction with
  | zero => exact funext differences_zero
  | succ k ih =>
    change killed (payoff switchGain k.val) = differences k.succ
    rw [show payoff switchGain k.val = differences k.castSucc from ih]
    exact funext (differences_step k)

private theorem tail_gain_nonneg (k : ℕ) (i : V) : 0 ≤ payoff switchGain (k+7) i := by
  induction k generalizing i with
  | zero =>
    change 0 ≤ payoff switchGain (7 : Fin 8).val i
    rw [differences_correct]
    exact (by decide +kernel : ∀ j : V, 0 ≤ differences 7 j) i
  | succ k ih =>
    change 0 ≤ killed (payoff switchGain (k+7)) i
    simpa [killed, alive] using killed_mono (f := fun _ => 0) ih i

/-- Unnormalized Poisson weight at time 17 for a unit-rate clock. -/
def weight (k : ℕ) : ℚ := 17 ^ k / k.factorial

private theorem weight_nonneg (k : ℕ) : 0 ≤ weight k := by unfold weight; positivity

private theorem weight_hasSum : HasSum (fun k => (weight k : ℝ)) (Real.exp 17) := by
  simpa [weight, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (17 : ℝ)

private theorem weighted_summable (f : V → ℚ) (x : V) :
    Summable fun k => ((weight k * payoff f k x : ℚ) : ℝ) := by
  let B : ℚ := ∑ i, |f i|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h : ∀ i, |f i| ≤ B := fun i => Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (mem_univ i)
  refine Summable.of_norm_bounded (g := fun k => (weight k : ℝ) * B)
    (weight_hasSum.summable.mul_right _) ?_
  intro k
  rw [Real.norm_eq_abs, Rat.cast_mul, abs_mul, abs_of_nonneg (by exact_mod_cast weight_nonneg k)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast payoff_abs_le f hB h k x)
    (by exact_mod_cast weight_nonneg k)

private theorem prefix_positive : 0 < ∑ k : Fin 7, weight k.val * differences k.castSucc 1 := by decide +kernel

theorem poisson_gain_positive :
    0 < ∑' k, ((weight k * payoff switchGain k 1 : ℚ) : ℝ) := by
  rw [← (weighted_summable switchGain 1).sum_add_tsum_nat_add 7]
  apply add_pos_of_pos_of_nonneg
  · rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [show ∀ k : Fin 7, payoff switchGain k.val = differences k.castSucc from
      fun k => differences_correct k.castSucc]
    exact_mod_cast prefix_positive
  · apply tsum_nonneg
    intro k
    exact_mod_cast mul_nonneg (weight_nonneg _) (tail_gain_nonneg k 1)

end
end CatMouse

/-! ## Probabilities of individual jump paths -/

namespace CatMouse

open Finset

/-- A path of n jumps specifies its n successive destinations. Its mass is
the product of the transition probabilities of the successive edges. -/
def pathMass (i : V) : {n : ℕ} → (Fin n → V) → ℚ
  | 0, _ => 1
  | _ + 1, w => P i (w 0) * pathMass (w 0) (Fin.tail w)

def pathEnd (i : V) : {n : ℕ} → (Fin n → V) → V
  | 0, _ => i
  | _ + 1, w => pathEnd (w 0) (Fin.tail w)

private theorem sum_paths_succ {n : ℕ} {R : Type*} [AddCommMonoid R]
    (F : (Fin (n+1) → V) → R) :
    (∑ w, F w) = ∑ j, ∑ w : Fin n → V, F (Fin.cons j w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => V)) F,
    Fintype.sum_prod_type]
  rfl

theorem pathMass_nonneg (i : V) {n : ℕ} (w : Fin n → V) : 0 ≤ pathMass i w := by
  induction n generalizing i with
  | zero => simp [pathMass]
  | succ n ih => exact mul_nonneg (P_nonneg _ _) (ih _ _)

theorem pathMass_total (i : V) (n : ℕ) : ∑ w : Fin n → V, pathMass i w = 1 := by
  induction n generalizing i with
  | zero => simp [pathMass]
  | succ n ih =>
    rw [sum_paths_succ]
    simp [pathMass, ← Finset.mul_sum, ih, P_sum]

/-- Expectation of the terminal payoff restricted to paths avoiding a at all
n + 1 visited positions, including the initial position. -/
def pathExpectation (a : V) (f : V → ℚ) (n : ℕ) (i : V) : ℚ :=
  ∑ w : Fin n → V, if i ≠ a ∧ ∀ k, w k ≠ a then pathMass i w * f (pathEnd i w) else 0

theorem pathExpectation_zero (a : V) (f : V → ℚ) (i : V) :
    pathExpectation a f 0 i = if i = a then 0 else f i := by
  by_cases h : i = a <;> simp [pathExpectation, pathMass, pathEnd, h]

theorem pathExpectation_succ (a : V) (f : V → ℚ) (n : ℕ) (i : V) :
    pathExpectation a f (n+1) i =
      if i = a then 0 else ∑ j, P i j * pathExpectation a f n j := by
  by_cases h : i = a
  · simp [pathExpectation, h]
  · simp only [h, ite_false]
    unfold pathExpectation
    rw [sum_paths_succ]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
      pathMass, pathEnd, Fin.tail_cons]
    split <;> simp_all [mul_assoc]

theorem payoff_pathExpectation (f : V → ℚ) (n : ℕ) (i : V) :
    payoff f n i = pathExpectation 10 f n i := by
  induction n generalizing i with
  | zero => simp [payoff, alive, pathExpectation_zero]
  | succ n ih => simp [payoff, killed, alive, pathExpectation_succ, ih]

theorem survives_pathExpectation (a : V) (n : ℕ) (i : V) :
    survives a n i = (pathExpectation a (fun _ => 1) n i : ℝ) := by
  induction n generalizing i with
  | zero => simp [survives, pathExpectation_zero]; split <;> simp
  | succ n ih =>
    rw [survives, pathExpectation_succ]
    split <;> simp [ih]


end CatMouse

/-! ## The deterministic switch at clock time 17 -/

namespace CatMouse
open Finset
section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Number of surviving holding intervals in conditional expectation, given k jumps
before the move. The interval after the last jump is included. -/
def liveIntervals (k : ℕ) (i : V) : ℚ :=
  ∑ j ∈ range (k+1), payoff (fun _ => 1) j i

private theorem survival_increment (k : ℕ) :
    (fun i => payoff (H 10) k i - payoff (H 10) (k+1) i) = payoff (fun _ => 1) k := by
  induction k with
  | zero =>
    funext i
    exact (by decide +kernel : ∀ x : V,
      payoff (H 10) 0 x - payoff (H 10) 1 x = payoff (fun _ => 1) 0 x) i
  | succ k ih =>
    change (fun i => killed (payoff (H 10) k) i - killed (payoff (H 10) (k+1)) i) = _
    rw [← killed_sub, ih]
    rfl

private theorem liveIntervals_eq (k : ℕ) (i : V) :
    liveIntervals k i = payoff (H 10) 0 i - payoff (H 10) (k+1) i := by
  induction k with
  | zero => simpa [liveIntervals] using (congrFun (survival_increment 0) i).symm
  | succ k ih =>
    change (∑ j ∈ range (k+1+1), payoff (fun _ => 1) j i) = _
    rw [sum_range_succ, ← liveIntervals, ih, ← congrFun (survival_increment (k+1)) i]
    simp

/-- Expected time accumulated up to capture or the switch. Conditional on k Poisson
arrivals, each of the k+1 spacings has mean 17/(k+1). -/
noncomputable def preSwitchTime (i : V) : ℝ :=
  Real.exp (-17) * ∑' k : ℕ,
    ((weight k * (17 / (k+1 : ℚ)) * liveIntervals k i : ℚ) : ℝ)

/-- Expected terminal payoff following the surviving jump chain to clock time 17. -/
noncomputable def continuation (f : V → ℚ) (i : V) : ℝ :=
  Real.exp (-17) * ∑' k, ((weight k * payoff f k i : ℚ) : ℝ)

/-- A mouse hides at 10 until time 17, moves to b, then remains there.
A surviving cat already at b contributes zero remaining time. -/
noncomputable def meetingMean (b i : V) : ℝ := preSwitchTime i + continuation (H b) i

private theorem next_weight (k : ℕ) : weight k * (17 / (k+1 : ℚ)) = weight (k+1) := by
  simp only [weight, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_mul_div_comm, mul_comm (k+1 : ℚ)]

theorem wait_decomposition (i : V) :
    preSwitchTime i + continuation (H 10) i = (payoff (H 10) 0 i : ℝ) := by
  let a := payoff (H 10) 0 i
  let t (k : ℕ) : ℝ := (weight k : ℝ) * a - ((weight k * payoff (H 10) k i : ℚ) : ℝ)
  have hs := (weight_hasSum.summable.mul_right (a : ℝ)).sub (weighted_summable (H 10) i)
  have ht : Summable t := hs
  have h0 : t 0 = 0 := by simp [t, a]
  have hshift : (∑' k, t (k+1)) = ∑' k, t k := by
    simpa only [h0, zero_add] using ht.tsum_eq_zero_add.symm
  have heq (k : ℕ) : ((weight k * (17 / (k+1 : ℚ)) * liveIntervals k i : ℚ) : ℝ) =
      t (k+1) := by
    rw [next_weight, liveIntervals_eq]
    simp [t, a, mul_sub]
  simp only [preSwitchTime, continuation, heq, hshift, ← mul_add]
  change Real.exp (-17) * ((∑' k, ((weight k : ℝ) * a -
    ((weight k * payoff (H 10) k i : ℚ) : ℝ))) + _) = _
  rw [Summable.tsum_sub (weight_hasSum.summable.mul_right _) (weighted_summable _ _),
    sub_add_cancel, tsum_mul_right, weight_hasSum.tsum_eq, ← mul_assoc, ← Real.exp_add]
  simp [a]

theorem switch_gain_identity (i : V) :
    meetingMean 9 i = (H 10 i : ℝ) + continuation switchGain i := by
  have h0 : payoff (H 10) 0 i = H 10 i := (by decide +kernel : ∀ j, payoff (H 10) 0 j = H 10 j) i
  have base := wait_decomposition i
  rw [h0] at base
  have sub := (weighted_summable (H 9) i).tsum_sub (weighted_summable (H 10) i)
  have diff : continuation switchGain i = continuation (H 9) i - continuation (H 10) i := by
    unfold continuation
    rw [← mul_sub, ← sub]
    congr 1
    apply tsum_congr
    intro k
    change ((weight k * payoff (fun i => H 9 i - H 10 i) k i : ℚ) : ℝ) = _
    rw [payoff_sub]
    push_cast
    ring
  unfold meetingMean
  linarith

theorem moving_beats_static : (378 : ℝ) / 11 < meetingMean 9 1 := by
  rw [switch_gain_identity, show H 10 1 = 378 / 11 from by decide +kernel]
  push_cast
  exact lt_add_of_pos_right _ (mul_pos (Real.exp_pos _) poisson_gain_positive)

end
end CatMouse

/-! ## Survival-integral interpretation of the waiting cost -/

namespace CatMouse
noncomputable section
open scoped Interval
open MeasureTheory Set

private def expGen (a : ℕ → ℝ) (x : ℝ) := ∑' k : ℕ, x^k/k.factorial*a k

private theorem expGen_sum {a : ℕ → ℝ} {B : ℝ} (ha : ∀ k, |a k| ≤ B) (x : ℝ) :
    Summable (fun k : ℕ => x^k/k.factorial*a k) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => |x|^k/k.factorial*B)
    ((NormedSpace.expSeries_div_hasSum_exp |x|).summable.mul_right B) ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ k.factorial)]
  exact mul_le_mul_of_nonneg_left (ha k) (by positivity)

private theorem expGen_deriv {a : ℕ → ℝ} {B : ℝ} (ha : ∀ k, |a k| ≤ B) (x : ℝ) :
    HasDerivAt (expGen a) (expGen (fun k => a (k+1)) x) x := by
  let R := |x|+1
  have hR : 0 < R := by dsimp [R]; positivity
  let g (k : ℕ) (z : ℝ) := z^(k+1)/(k+1).factorial*a (k+1)
  let dg (k : ℕ) (z : ℝ) := z^k/k.factorial*a (k+1)
  have hd (k : ℕ) (z : ℝ) : HasDerivAt (g k) (dg k z) z := by
    convert (((hasDerivAt_pow (k+1) z).div_const ((k+1).factorial : ℝ)).mul_const (a (k+1))) using 1
    dsimp [dg]
    simp [Nat.factorial_succ]
    left
    field_simp
  have hs := (NormedSpace.expSeries_div_hasSum_exp R).summable.mul_right B
  have hbound (k : ℕ) (z : ℝ) (hz : z ∈ Ioo (-R) R) : ‖dg k z‖ ≤ R^k/k.factorial*B := by
    have hz' := (abs_lt.mpr hz).le
    simp only [dg, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ k.factorial)]
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz' _) (by positivity))
      (ha _) (abs_nonneg _) (by positivity)
  have hz : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have hs0 : Summable (fun k => g k 0) := by simp [g]
  have hx : x ∈ Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith)
  have ht := hasDerivAt_tsum_of_isPreconnected hs isOpen_Ioo isPreconnected_Ioo
    (fun k z _ => hd k z) hbound hz hs0 hx
  have he : expGen a = fun z => a 0 + ∑' k, g k z := by
    funext z
    simpa [expGen, g] using (expGen_sum ha z).tsum_eq_zero_add
  rw [he]
  exact ht.const_add _

private theorem boundedPay (f : V → ℚ) (i : V) :
    ∃ B : ℝ, ∀ k, |(payoff f k i : ℝ)| ≤ B := by
  let B : ℚ := ∑ j, |f j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hf : ∀ j, |f j| ≤ B := fun j => Finset.single_le_sum (fun k _ => abs_nonneg (f k)) (Finset.mem_univ j)
  exact ⟨B, fun k => by exact_mod_cast payoff_abs_le f hB hf k i⟩

/-- Elapsed time before capture or the move equals the integral of the
surviving mass under the rate-one Poisson clock. -/
theorem preSwitchTime_survival_integral (i : V) : preSwitchTime i =
    ∫ t in (0 : ℝ)..17, Real.exp (-t) *
      ∑' k : ℕ, t^k/k.factorial * (payoff (fun _ => 1) k i : ℝ) := by
  let a (k : ℕ) : ℝ := payoff (H 10) k i
  let s (k : ℕ) : ℝ := payoff (fun _ => 1) k i
  obtain ⟨B, hB⟩ := boundedPay (H 10) i
  obtain ⟨D, hD⟩ := boundedPay (fun _ => 1) i
  have ha : ∀ k, |a k| ≤ B := hB
  have hs : ∀ k, |s k| ≤ D := hD
  have hdiff (k : ℕ) : s k = a k - a (k+1) := by
    dsimp [s,a]
    exact_mod_cast (congrFun (survival_increment k) i).symm
  have hid (t : ℝ) : expGen s t = expGen a t - expGen (fun k => a (k+1)) t := by
    unfold expGen
    rw [← (expGen_sum ha t).tsum_sub (expGen_sum (fun k => ha (k+1)) t)]
    exact tsum_congr fun k => by rw [hdiff, mul_sub]
  let F (t : ℝ) := -(Real.exp (-t) * expGen a t)
  have hex (t : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg.exp)
  have hF (t : ℝ) : HasDerivAt F (Real.exp (-t)*expGen s t) t := by
    convert ((hex t).mul (expGen_deriv ha t)).neg using 1
    rw [hid]
    ring
  have hcont : Continuous (fun t : ℝ => Real.exp (-t)*expGen s t) :=
    (Real.continuous_exp.comp continuous_neg).mul
      (continuous_iff_continuousAt.mpr fun t => (expGen_deriv hs t).continuousAt)
  change preSwitchTime i = ∫ t in (0 : ℝ)..17, Real.exp (-t)*expGen s t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hcont.intervalIntegrable _ _)]
  have hzero : expGen a 0 = a 0 := by
    unfold expGen
    rw [(expGen_sum ha 0).tsum_eq_zero_add]
    simp
  have hlast : Real.exp (-17)*expGen a 17 = continuation (H 10) i := by
    unfold continuation expGen
    simp [weight, a]
  dsimp only [F]
  rw [hzero, hlast]
  simp only [neg_zero, Real.exp_zero, one_mul, sub_neg_eq_add]
  linarith only [wait_decomposition i, show a 0 = (payoff (H 10) 0 i : ℝ) from rfl]

end
end CatMouse

/-! ## The meeting mean as two continuous-time survival integrals -/

namespace CatMouse
open Finset Set MeasureTheory
open scoped Interval

/-- Terminal payoff detecting exactly one surviving endpoint. -/
def atVertex (j x : V) : ℚ := if j = x then 1 else 0

private theorem payoff_by_endpoint (f : V → ℚ) (k : ℕ) (i : V) :
    payoff f k i = ∑ j, payoff (atVertex j) k i * f j := by
  simp only [payoff_pathExpectation, pathExpectation, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : i ≠ 10 ∧ ∀ l, w l ≠ 10
  · simp [h, atVertex, mul_ite]
  · simp [h]

/-- A surviving cat at j contributes its full continuation payoff from j. -/
theorem continuation_by_endpoint (f : V → ℚ) (i : V) :
    continuation f i = ∑ j, continuation (atVertex j) i * (f j : ℝ) := by
  let A (j : V) (k : ℕ) : ℝ := ((weight k * payoff (atVertex j) k i : ℚ) : ℝ)
  have h (k : ℕ) : ((weight k * payoff f k i : ℚ) : ℝ) = ∑ j, A j k * (f j : ℝ) := by
    rw [payoff_by_endpoint f, Finset.mul_sum]
    simp [A, mul_assoc]
  have hs (j : V) : Summable (fun k => A j k * (f j : ℝ)) :=
    (weighted_summable (atVertex j) i).mul_right _
  unfold continuation
  simp only [h, Summable.tsum_finsetSum (fun j _ => hs j), tsum_mul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (mul_assoc _ _ _).symm

/-- The continuous-clock meeting mean splits at the move into elapsed survival
and the remaining survival integral, weighted by each surviving endpoint. -/
theorem meetingMean_survival_integrals (b i : V) : meetingMean b i =
    (∫ t in (0 : ℝ)..17, Real.exp (-t) *
      ∑' k : ℕ, t^k/k.factorial * survives 10 k i) +
    ∑ j, continuation (atVertex j) i *
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
        ∑' k : ℕ, t^k/k.factorial * survives b k j := by
  unfold meetingMean
  rw [preSwitchTime_survival_integral, continuation_by_endpoint]
  congr 1
  · simp only [survives_pathExpectation, payoff_pathExpectation]
  · exact Finset.sum_congr rfl fun j _ => congrArg _ (static_survival_integral b j)

end CatMouse

/-! ## Optimization for fixed and stationary initial laws -/

namespace CatMouse
open Finset

/-- The simple graph corresponding to the neighbor lists. -/
def G : SimpleGraph V where
  Adj x y := y ∈ neighbors x
  symm := ⟨fun x y => (simple_undirected.2 x y).mp⟩
  loopless := ⟨fun x => (simple_undirected.1 x).1⟩

instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (j ∈ neighbors i))

theorem graph_degree : ∀ i : V, G.degree i = degree i := by decide +kernel

theorem total_degree : ∑ i, degree i = 34 := by decide +kernel

theorem walk_support (x y : V) : 0 < P x y ↔ G.Adj x y := by
  exact (by decide +kernel : ∀ i j : V, 0 < P i j ↔ j ∈ neighbors i) x y

def stationaryHiding (a : V) : ℚ := ∑ i, stationary i * H a i

theorem stationary_hiding_optimum :
    IsGreatest (Set.range stationaryHiding) (10585 / 374) := by
  refine ⟨⟨9, ?_⟩, ?_⟩
  · decide +kernel
  · rintro x ⟨a,rfl⟩
    exact (by decide +kernel : ∀ i : V, stationaryHiding i ≤ 10585 / 374) a

theorem stationary_hiding_bound (a : V) : stationaryHiding a < 378 / 11 :=
  lt_of_le_of_lt (stationary_hiding_optimum.2 (Set.mem_range_self a)) (by norm_num)

theorem static_optimum :
    IsGreatest (Set.range (fun z : V × V => H z.2 z.1)) (378 / 11) := by
  exact ⟨⟨(1, 10), H_attains_max⟩, by rintro _ ⟨⟨i,a⟩,rfl⟩; exact H_le_max a i⟩

/-- Each legal static hiding choice loses to this one scheduled move. -/
theorem moving_beats_every_hide :
    G.Adj 10 9 ∧ ∀ a i : V, (∑' k, survives a k i) < meetingMean 9 1 := by
  refine ⟨legal_move, fun a i => ?_⟩
  rw [static_mean]
  exact lt_of_le_of_lt (by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 (H_le_max a i)) moving_beats_static

private def meanUnderPi (f : V → ℚ) : ℚ := ∑ i, stationary i * f i

private theorem killed_mean_le {f : V → ℚ} (hf : ∀ i, 0 ≤ f i) :
    meanUnderPi (killed f) ≤ meanUnderPi f := by
  unfold meanUnderPi
  calc
    _ ≤ ∑ i, stationary i * ∑ j, P i j * f j := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (stationary_pos i).le
      unfold killed alive
      split
      · exact sum_nonneg fun j _ => mul_nonneg (P_nonneg _ _) (hf j)
      · rfl
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      simp_rw [← mul_assoc, ← sum_mul, invariant]

private theorem gain_mean_bound (k : ℕ) : meanUnderPi (payoff switchGain k) ≤ 5/2 := by
  by_cases hk : k < 7
  · let j : Fin 7 := ⟨k, hk⟩
    rw [show payoff switchGain k = differences j.castSucc from differences_correct j.castSucc]
    exact (by decide +kernel : ∀ m : Fin 7, meanUnderPi (differences m.castSucc) ≤ 5/2) j
  · obtain ⟨n,rfl⟩ : ∃ n, k = n+7 := ⟨k-7, by omega⟩
    induction n with
    | zero =>
      rw [show payoff switchGain (0+7) = differences 7 from differences_correct 7]
      decide +kernel
    | succ n ih =>
      exact (killed_mean_le (tail_gain_nonneg n)).trans (ih (by omega))

private theorem continuation_mean_le :
    (∑ i, (stationary i : ℝ) * continuation switchGain i) ≤ 5/2 := by
  let T (i : V) (k : ℕ) : ℝ := (stationary i : ℝ) * ↑(weight k * payoff switchGain k i)
  have hs (i : V) : Summable (T i) := (weighted_summable switchGain i).mul_left _
  have hrow (i : V) :
      (stationary i : ℝ) * continuation switchGain i = Real.exp (-17) * ∑' k, T i k := by
    unfold continuation T
    rw [tsum_mul_left]
    ring
  simp_rw [hrow, ← mul_sum]
  rw [← Summable.tsum_finsetSum (fun i _ => hs i)]
  have point (k : ℕ) : (∑ i, T i k) ≤ (weight k : ℝ) * (5/2) := by
    have e : (∑ i, T i k) = (weight k : ℝ) * (meanUnderPi (payoff switchGain k) : ℝ) := by
      unfold T meanUnderPi
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 (gain_mean_bound k))
      (by exact_mod_cast weight_nonneg k)
  calc
    _ ≤ Real.exp (-17) * (∑' k, (weight k : ℝ) * (5/2)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Summable.tsum_le_tsum point (summable_sum (fun i _ => hs i))
        (weight_hasSum.summable.mul_right _)
    _ = _ := by rw [tsum_mul_right, weight_hasSum.tsum_eq, ← mul_assoc, ← Real.exp_add]; norm_num

/-- With a stationary cat, the same move even falls below the best stationary hide. -/
theorem stationary_move_below_optimum :
    (∑ i, (stationary i : ℝ) * meetingMean 9 i) < (10585 : ℝ)/374 := by
  simp_rw [switch_gain_identity, mul_add, sum_add_distrib]
  have h₁ : (∑ i, (stationary i : ℝ) * (H 10 i : ℝ)) = 9497 / 374 := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (by decide +kernel : stationaryHiding 10 = 9497 / 374)
    simpa [stationaryHiding] using h
  rw [h₁]
  linarith [continuation_mean_le]


end CatMouse

/-! ## Metropolis transitions and the complete-graph spectrum -/

namespace CompleteWalk

noncomputable section
open scoped BigOperators

/-- The vertices are the identity and its d distinct neighbours, so n = d + 1. -/
abbrev Vertex (d : ℕ) := Option (Fin d)

def mass0 (d p : ℝ) := (1 + (d - 1) * p) / (d + 1 - p)
def mass1 (d p : ℝ) := (1 - p) / (d + 1 - p)
def target (d : ℕ) (p : ℝ) : Vertex d → ℝ
  | none => mass0 d p
  | some _ => mass1 d p

private theorem masses {d p : ℝ} (hd : 1 ≤ d) (hp : 0 ≤ p) (hp1 : p < 1) :
    0 < mass1 d p ∧ mass1 d p ≤ mass0 d p ∧ mass0 d p + d * mass1 d p = 1 := by
  have h : 0 < d + 1 - p := by linarith
  unfold mass0 mass1
  refine ⟨div_pos (by linarith) h, (div_le_div_iff_of_pos_right h).2 ?_, ?_⟩
  · nlinarith [mul_nonneg (by linarith : 0 ≤ d) hp]
  · field_simp
    ring

/-- One step of the symmetric complete-graph walk on a density or observable. -/
def proposalStep {d : ℕ} (f : Vertex d → ℝ) (x : Vertex d) : ℝ :=
  ((∑ y, f y) - f x) / d

/-- The first-step equation for geometric stopping, with uniform target at zero. -/
def GeometricTarget {d : ℕ} (p : ℝ) (f : Vertex d → ℝ) : Prop :=
  (∑ x, f x) = 1 ∧ ∀ x, f x = (if x = none then p else 0) + (1-p) * proposalStep f x

theorem target_iff {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1)
    (f : Vertex d → ℝ) : GeometricTarget p f ↔ f = target d p := by
  have hD : 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hden : (d : ℝ)+1-p ≠ 0 := by linarith
  obtain ⟨_, _, hm⟩ := masses hD hp hp1
  constructor
  · rintro ⟨hs, hx⟩
    funext x
    specialize hx x
    unfold proposalStep at hx
    rw [hs] at hx
    cases x <;> simp [target, mass0, mass1] at hx ⊢ <;> field_simp [hd0, hden] at hx ⊢ <;> linarith
  · rintro rfl
    have hs : (∑ x, target d p x) = 1 := by simpa [Fintype.sum_option, target] using hm
    refine ⟨hs, fun x => ?_⟩
    unfold proposalStep
    rw [hs]
    cases x <;> simp [target, mass0, mass1] <;> field_simp [hd0, hden] <;> ring

def rate (d p : ℝ) := mass1 d p / mass0 d p

/-- The expectation after one Metropolis step, written as accepted increments.
The summand at the current vertex vanishes. -/
def metropolis {d : ℕ} (p : ℝ) (f : Vertex d → ℝ) (x : Vertex d) : ℝ :=
  f x + (∑ y, min 1 (target d p y / target d p x) * (f y - f x)) / d

def action {d : ℕ} (r : ℝ) (f : Vertex d → ℝ) : Vertex d → ℝ
  | none => (1-r)*f none + r*(∑ i : Fin d, f (some i))/d
  | some i => (f none + (∑ j : Fin d, f (some j)) - f (some i))/d

theorem metropolis_action {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1)
    (f : Vertex d → ℝ) : metropolis p f = action (rate d p) f := by
  have hD : 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  obtain ⟨hb, hba, _⟩ := masses hD hp hp1
  have ha := lt_of_lt_of_le hb hba
  have hab := (one_le_div hb).2 hba
  have hrat := (div_le_one ha).2 hba
  funext x
  cases x <;>
    simp [metropolis, action, Fintype.sum_option, target, min_eq_right hrat, min_eq_left hab,
      div_self hb.ne', Finset.mul_sum, Finset.sum_sub_distrib, rate, mul_sub] <;>
    field_simp [hd0, ha.ne'] <;> ring

/-- A nonzero eigenfunction, with the eigen-equation imposed at every vertex. -/
def Eigen {d : ℕ} (P : (Vertex d → ℝ) → Vertex d → ℝ) (t : ℝ) : Prop :=
  ∃ f : Vertex d → ℝ, (∃ x, f x ≠ 0) ∧ ∀ x, P f x = t * f x

def secondValue (d r : ℝ) := 1-r-1/d

private theorem spectral_cases {d : ℕ} (hd : 2 ≤ d) {r t : ℝ} (ht : Eigen (action (d := d) r) t) :
    t = 1 ∨ t = secondValue d r ∨ t = -1/(d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  obtain ⟨f, ⟨x,hx⟩, hf⟩ := ht
  by_cases htneg : t = -1/(d : ℝ)
  · exact Or.inr (Or.inr htneg)
  have htn : t * d + 1 ≠ 0 := by
    intro he
    apply htneg
    apply (eq_div_iff hd0).2
    linarith
  let i : Fin d := ⟨0, by omega⟩
  have hc (j : Fin d) : f (some j) = f (some i) := by
    have hj := hf (some j)
    have hi := hf (some i)
    simp only [action] at hj hi
    field_simp [hd0] at hj hi
    apply (mul_left_cancel₀ htn)
    linarith only [hj, hi]
  have hs : (∑ j : Fin d, f (some j)) = d * f (some i) := by
    simp [hc]
  have he := hf none
  have hi := hf (some i)
  simp only [action, hs] at he hi
  field_simp [hd0] at he hi
  by_cases heq : f none = f (some i)
  · have hn : f (some i) ≠ 0 := by
      intro hz
      apply hx
      cases x with
      | none => exact heq.trans hz
      | some j => exact (hc j).trans hz
    left
    rw [heq] at hi
    have hprod : (t-1) * ((d : ℝ) * f (some i)) = 0 := by linarith only [hi]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (mul_ne_zero hd0 hn))
  · right; left
    unfold secondValue
    field_simp [hd0]
    have hprod : (t * d - (d - r*d - 1)) * (f none - f (some i)) = 0 := by
      linear_combination -(d : ℝ) * he + hi
    have h := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr heq)
    linarith

private theorem eigen_top {d : ℕ} (hd : 2 ≤ d) (r : ℝ) : Eigen (action (d := d) r) 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  refine ⟨fun _ => 1, ⟨none, one_ne_zero⟩, fun x => ?_⟩
  cases x <;> simp [action, hd0]

private theorem eigen_second {d : ℕ} (hd : 2 ≤ d) (r : ℝ) :
    Eigen (action (d := d) r) (secondValue d r) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  let f : Vertex d → ℝ := fun x => if x = none then -r*d else 1
  refine ⟨f, ⟨some ⟨0, by omega⟩, by simp [f]⟩, fun x => ?_⟩
  cases x <;> simp [f, action, secondValue] <;> field_simp [hd0] <;> ring

private theorem eigen_contrast {d : ℕ} (hd : 2 ≤ d) :
    ∀ r : ℝ, Eigen (action (d := d) r) (-1/(d : ℝ)) := by
  intro r
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have h' := congrArg Fin.val h; simp [i,j] at h'
  let f : Vertex d → ℝ := fun x => (if x = some i then 1 else 0) - (if x = some j then 1 else 0)
  have hs : (∑ k : Fin d, f (some k)) = 0 := by simp [f, Finset.sum_sub_distrib]
  refine ⟨f, ⟨some i, by simp [f, hij]⟩, fun x => ?_⟩
  cases x <;> simp only [action, hs] <;> simp [f]
  ring

theorem spectrum {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) (t : ℝ) :
    Eigen (metropolis (d := d) p) t ↔ t = 1 ∨ t = secondValue d (rate d p) ∨ t = -1/(d : ℝ) := by
  have hop : metropolis (d := d) p = action (rate d p) := funext (metropolis_action hd hp hp1)
  rw [hop]
  constructor
  · exact spectral_cases hd
  · rintro (rfl | rfl | rfl)
    · exact eigen_top hd _
    · exact eigen_second hd _
    · exact eigen_contrast hd _

/-- The unique top eigendirection consists of the constant functions. -/
theorem top_simple {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1)
    (f : Vertex d → ℝ) (hf : metropolis p f = f) : ∀ x, f x = f none := by
  rw [metropolis_action hd hp hp1] at hf
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  let i : Fin d := ⟨0, by omega⟩
  have h (j : Fin d) := congrFun hf (some j)
  simp only [action] at h
  have hc (j : Fin d) : f (some j) = f (some i) := by
    have hj := (div_eq_iff hd0).1 (h j)
    have hi := (div_eq_iff hd0).1 (h i)
    apply (mul_left_cancel₀ (by positivity : (d : ℝ)+1 ≠ 0))
    linarith only [hi, hj]
  have hs : (∑ j : Fin d, f (some j)) = d * f (some i) := by simp [hc]
  have hi := (div_eq_iff hd0).1 (h i)
  rw [hs] at hi
  rintro (_ | j)
  · rfl
  · rw [hc j]; linarith only [hi]

theorem second_is_greatest {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) :
    IsGreatest {t : ℝ | Eigen (metropolis (d := d) p) t ∧ t < 1} (secondValue d (rate d p)) := by
  have hD : 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨hb, hba, _⟩ := masses hD hp hp1
  have ha := lt_of_lt_of_le hb hba
  have hr : rate d p ≤ 1 := (div_le_one ha).2 hba
  have hr0 : 0 < rate d p := div_pos hb ha
  have hd0 : 0 < 1/(d : ℝ) := by positivity
  refine ⟨⟨(spectrum hd hp hp1 _).2 (Or.inr (Or.inl rfl)), by unfold secondValue; linarith⟩, ?_⟩
  rintro t ⟨ht,hu⟩
  rcases (spectrum hd hp hp1 t).1 ht with h | h | h
  · linarith
  · exact le_of_eq h
  · rw [h, neg_div, secondValue]; linarith

/-- Reciprocal spectral gap, with the second eigenvalue certified above. -/
def relaxation (d : ℕ) (p : ℝ) := 1/(1-secondValue d (rate d p))

theorem relaxation_eq {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) :
    relaxation d p = d * mass0 d p := by
  have hD : 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨hb, hba, hm⟩ := masses hD hp hp1
  have ha := lt_of_lt_of_le hb hba
  have hd0 : (0 : ℝ) < d := by positivity
  have hr : 0 < mass1 d p / mass0 d p + 1/d := by positivity
  unfold relaxation secondValue rate
  rw [show 1-(1-mass1 d p/mass0 d p-1/d) = mass1 d p/mass0 d p+1/d by ring]
  apply (div_eq_iff hr.ne').2
  field_simp [hd0.ne', ha.ne']
  nlinarith

theorem strictly_increasing {d : ℕ} (hd : 2 ≤ d) :
    StrictMonoOn (relaxation d) (Set.Ico 0 1) := by
  intro p hp q hq hpq
  rw [relaxation_eq hd hp.1 hp.2, relaxation_eq hd hq.1 hq.2]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  unfold mass0
  have hd0 : 0 < (d : ℝ) := by positivity
  apply (div_lt_div_iff₀ (by linarith [hp.2]) (by linarith [hq.2])).2
  nlinarith [mul_pos (sq_pos_of_pos hd0) (sub_pos.mpr hpq)]

theorem half_ratio {d : ℕ} (hd : 2 ≤ d) :
    relaxation d (1/2) / relaxation d 0 = 1+(d : ℝ)^2/(2*d+1) := by
  have hd0 : (0 : ℝ) < d := by positivity
  rw [relaxation_eq hd (by norm_num) (by norm_num), relaxation_eq hd (by norm_num) (by norm_num)]
  unfold mass0
  have hn : 2*(d : ℝ)+1 ≠ 0 := by positivity
  field_simp [hn, hd0.ne']
  ring_nf
  field_simp
  ring

theorem ratio_unbounded (C : ℝ) : ∃ d : ℕ, 2 ≤ d ∧ C < relaxation d (1/2) / relaxation d 0 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3*C)
  refine ⟨k+2, by omega, ?_⟩
  rw [half_ratio (by omega)]
  push_cast
  have hbound : ((k : ℝ)+2)/3 ≤ ((k : ℝ)+2)^2/(2*(k+2)+1) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (k : ℝ)]
  linarith

/-- Law after k ordinary steps from the identity. -/
def walkLaw (d : ℕ) : ℕ → Vertex d → ℝ
  | 0 => fun x => if x = none then 1 else 0
  | k+1 => proposalStep (walkLaw d k)

private def uniformMass (d : ℕ) : ℝ := 1/(d+1)
private def delta {d : ℕ} (x : Vertex d) : ℝ := if x = none then 1 else 0

private theorem walk_formula {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (x : Vertex d) :
    walkLaw d k x = uniformMass d + (delta x - uniformMass d)*(-1/(d : ℝ))^k := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hsum (a : ℝ) :
      (∑ y : Vertex d, (uniformMass d + (delta y-uniformMass d)*a)) = 1 := by
    simp [Fintype.sum_option, delta, uniformMass]
    field_simp
    ring
  induction k generalizing x with
  | zero => simp [walkLaw, delta]
  | succ k ih =>
    simp only [walkLaw, proposalStep, ih, hsum]
    simp only [pow_succ, uniformMass]
    field_simp [hd0.ne']
    ring

/-- Summing the actual k-step laws against the geometric stopping probabilities. -/
theorem geometric_series {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (x : Vertex d) :
    HasSum (fun k : ℕ => p*(1-p)^k * walkLaw d k x) (target d p x) := by
  have hD : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hq : ‖(1-p)*(-1/(d : ℝ))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> field_simp [hd0] <;> linarith
  have h1 := (hasSum_geometric_of_norm_lt_one (ξ := 1-p) (by
    rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1-p)]; linarith)).mul_left (p*uniformMass d)
  have h2 := (hasSum_geometric_of_norm_lt_one hq).mul_left (p*(delta x-uniformMass d))
  convert h1.add h2 using 1
  · funext k
    simp [walk_formula hd, mul_pow]
    ring
  · have hden : (d : ℝ)+1-p ≠ 0 := by linarith
    have hfrac : 1-(1-p)*(-1/(d : ℝ)) = (d+1-p)/d := by
      field_simp [hd0.ne']
      ring
    rw [hfrac, inv_div]
    cases x <;> simp [target, mass0, mass1, uniformMass, delta] <;>
      field_simp [hd0.ne', hp.ne', hden] <;> ring

private theorem contrast_iff {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (f : Vertex d → ℝ) :
    (∀ x, metropolis p f x = (-1/(d : ℝ))*f x) ↔ f none = 0 ∧ (∑ i : Fin d, f (some i)) = 0 := by
  have hD : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨hb, hba, _⟩ := masses (by linarith : 1 ≤ (d : ℝ)) hp.le hp1
  have ha := lt_of_lt_of_le hb hba
  have hr : rate d p < 1 := by
    apply (div_lt_one ha).2
    unfold mass1 mass0
    apply (div_lt_div_iff_of_pos_right (by linarith)).2
    nlinarith [mul_pos (by linarith : (0 : ℝ) < d) hp]
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [metropolis_action hd hp.le hp1]
  constructor
  · intro h
    let i : Fin d := ⟨0, by omega⟩
    have hi := h (some i)
    have he := h none
    simp only [action] at hi he
    field_simp [hd0] at hi he
    have hs : (∑ j : Fin d, f (some j)) = - f none := by linarith only [hi]
    rw [hs] at he
    have hz : ((1-rate d p)*((d : ℝ)+1))*f none = 0 := by linarith only [he]
    have hn := (mul_eq_zero.mp hz).resolve_left (by positivity)
    exact ⟨hn, by rw [hs, hn, neg_zero]⟩
  · rintro ⟨he, hs⟩ x
    cases x <;> simp [action, he, hs]
    ring

/-- For d = m+1 neighbours, the contrast eigenspace has m freely chosen real
coordinates. This gives multiplicity n-2 when the three eigenvalues are distinct. -/
theorem contrast_coordinates {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (v : Fin m → ℝ) : ∃! f : Vertex (m+1) → ℝ,
    (∀ x, metropolis p f x = (-1/((m+1 : ℕ) : ℝ))*f x) ∧
      ∀ j : Fin m, f (some j.succ) = v j := by
  let f : Vertex (m+1) → ℝ
    | none => 0
    | some i => Fin.cases (-(∑ j, v j)) v i
  have hcoord (j : Fin m) : f (some j.succ) = v j := rfl
  have he : f none = 0 := rfl
  have hs : (∑ i : Fin (m+1), f (some i)) = 0 := by
    rw [Fin.sum_univ_succ]
    simp [f]
  refine ⟨f, ⟨(contrast_iff (by omega) hp hp1 f).2 ⟨he, hs⟩, hcoord⟩, ?_⟩
  rintro g ⟨hg, hv⟩
  obtain ⟨hg0, hgs⟩ := (contrast_iff (by omega) hp hp1 g).1 hg
  rw [Fin.sum_univ_succ] at hgs
  simp only [hv] at hgs
  funext x
  cases x with
  | none => exact hg0
  | some i =>
    refine Fin.cases ?_ (fun j => hv j) i
    change g (some 0) = -(∑ j, v j)
    linarith only [hgs]

/-- Exact complete-graph result parametrized by the total number n of vertices. -/
theorem complete_graph_exact {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) :
    let d := n-1
    let a := target d p none
    a = 1/(n : ℝ) + ((n : ℝ)-1)^2*p/(n*(n-p)) ∧
    IsGreatest {t : ℝ | Eigen (metropolis (d := d) p) t ∧ t < 1}
      (1-1/(((n : ℝ)-1)*a)) ∧
    relaxation d p = ((n : ℝ)-1)*a ∧
    relaxation d (1/2)/relaxation d 0 = 1+((n : ℝ)-1)^2/(2*n-1) := by
  let d := n-1
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hn0 : (0 : ℝ) < n := by positivity
  have hn3 : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hcast : (d : ℝ) = n-1 := by dsimp [d]; rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  change mass0 d p = _ ∧ _ ∧ relaxation d p = _ ∧ relaxation d (1/2)/relaxation d 0 = _
  have hr := relaxation_eq hd hp hp1
  have hrec := congrArg (fun z : ℝ => 1/z) hr
  simp [relaxation] at hrec
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold mass0
    rw [hcast]
    have hnP : (n : ℝ)-p ≠ 0 := by linarith
    field_simp [hn0.ne', hnP]
    ring
  · change IsGreatest _ (1-1/(((n : ℝ)-1)*mass0 d p))
    rw [← hcast]
    convert second_is_greatest hd hp hp1 using 1
    simp only [one_div, mul_inv_rev]
    linarith only [hrec]
  · change relaxation d p = ((n : ℝ)-1)*mass0 d p
    simpa [hcast] using hr
  · rw [half_ratio hd, hcast]
    ring_nf





end
end CompleteWalk

/-! ## Identification with the cyclic Cayley presentation -/

namespace CompleteWalk
open Finset

/-- On the cyclic group, choose uniformly among all nonzero increments. -/
noncomputable def cayleyProposal {d : ℕ} (f : Fin (d+1) → ℝ) (x : Fin (d+1)) : ℝ :=
  (∑ s ∈ univ.erase 0, f (x+s)) / d

theorem cayley_proposal_eq {d : ℕ} (f : Vertex d → ℝ) (x : Fin (d+1)) :
    cayleyProposal (fun z => f (finSuccEquiv d z)) x = proposalStep f (finSuccEquiv d x) := by
  unfold cayleyProposal proposalStep
  rw [sum_erase_eq_sub (mem_univ _), add_zero]
  congr 2
  exact ((Equiv.addLeft x).trans (finSuccEquiv d)).sum_comp f

/-- Apply the acceptance probability to each nonzero cyclic increment. -/
noncomputable def cyclicMetropolis {d : ℕ} (p : ℝ) (f : Fin (d+1) → ℝ) (x : Fin (d+1)) : ℝ :=
  f x + (∑ s ∈ univ.erase 0,
    min 1 (target d p (finSuccEquiv d (x+s)) / target d p (finSuccEquiv d x)) *
      (f (x+s) - f x)) / d

theorem cyclic_metropolis_eq {d : ℕ} (p : ℝ) (f : Vertex d → ℝ) (x : Fin (d+1)) :
    cyclicMetropolis p (fun z => f (finSuccEquiv d z)) x = metropolis p f (finSuccEquiv d x) := by
  unfold cyclicMetropolis metropolis
  rw [sum_erase_eq_sub (mem_univ _), add_zero, sub_self, mul_zero, sub_zero]
  congr 2
  exact ((Equiv.addLeft x).trans (finSuccEquiv d)).sum_comp (fun z : Vertex d =>
    min 1 (target d p z / target d p (finSuccEquiv d x)) * (f z - f (finSuccEquiv d x)))


end CompleteWalk

/-! ## The reverse comparison on the twelve-cycle -/

namespace Cycle12
noncomputable section

private theorem neg_vertex : (-1 : Fin 12) = 11 := by decide

abbrev Vertex := Fin 12
abbrev Vector := Vertex → ℝ

def right (i : Vertex) : Vertex := i + 1
def left (i : Vertex) : Vertex := i - 1

def walk (v : Vector) (i : Vertex) : ℝ := (v (left i) + v (right i)) / 2

/-- The first-step equation for geometric stopping with success probability one half,
starting at vertex zero. The proposal is symmetric. -/
def GeometricHalf (v : Vector) : Prop :=
  ∀ i, v i = (if i = 0 then 1 / 2 else 0) + walk v i / 2

def mass : Vector := ![1351,362,97,26,7,2,1,2,7,26,97,362]
def target (i : Vertex) : ℝ := mass i / 2340

theorem target_probability : (∀ i, 0 < target i) ∧ ∑ i, target i = 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [target, mass, Matrix.cons_val_succ]
  · norm_num [Fin.sum_univ_succ, target, mass]

theorem target_geometric : GeometricHalf target := by
  intro i
  fin_cases i <;> norm_num [target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]

private theorem rows_geo (v : Vector) (h : GeometricHalf v) (i : Vertex) :
    v i - (v (i - 1) + v (i + 1)) / 4 = (if i = 0 then 1 / 2 else 0) := by
  have H := h i
  unfold walk left right at H
  linarith

theorem target_unique (v : Vector) (h : GeometricHalf v) : v = target := by
  have h0 := rows_geo v h (0 : Vertex)
  norm_num [right, left, Fin.reduceFinMk, neg_vertex] at h0
  rw [neg_vertex] at h0
  have h1 := rows_geo v h (1 : Vertex)
  norm_num [right, left, Fin.reduceFinMk, neg_vertex] at h1
  have h2 := rows_geo v h (2 : Vertex)
  norm_num [right, left, Fin.reduceFinMk, neg_vertex] at h2
  have h3 := rows_geo v h (3 : Vertex)
  norm_num [right, left, Fin.reduceFinMk, neg_vertex] at h3
  have h4 := rows_geo v h (4 : Vertex)
  norm_num [right, left, Fin.reduceFinMk, neg_vertex] at h4
  have h5 := rows_geo v h (5 : Vertex)
  norm_num [right, left, Fin.reduceFinMk, neg_vertex] at h5
  have h6 := rows_geo v h (6 : Vertex)
  norm_num [right, left, Fin.reduceFinMk, neg_vertex] at h6
  have h7 := rows_geo v h (7 : Vertex)
  norm_num [right, left, Fin.reduceFinMk, neg_vertex] at h7
  have h8 := rows_geo v h (8 : Vertex)
  norm_num [right, left, Fin.reduceFinMk, neg_vertex] at h8
  have h9 := rows_geo v h (9 : Vertex)
  norm_num [right, left, Fin.reduceFinMk, neg_vertex] at h9
  have h10 := rows_geo v h (10 : Vertex)
  norm_num [right, left, Fin.reduceFinMk, neg_vertex] at h10
  have h11 := rows_geo v h (11 : Vertex)
  norm_num [right, left, Fin.reduceFinMk, neg_vertex] at h11
  funext i
  fin_cases i
  · norm_num [target, mass, Matrix.cons_val_succ]
    linear_combination (1351 / 1170) * h0 + (181 / 585) * h1 + (97 / 1170) * h2 + (1 / 45) * h3 + (7 / 1170) * h4 + (1 / 585) * h5 + (1 / 1170) * h6 + (1 / 585) * h7 + (7 / 1170) * h8 + (1 / 45) * h9 + (97 / 1170) * h10 + (181 / 585) * h11
  · norm_num [target, mass, Matrix.cons_val_succ]
    linear_combination (181 / 585) * h0 + (1351 / 1170) * h1 + (181 / 585) * h2 + (97 / 1170) * h3 + (1 / 45) * h4 + (7 / 1170) * h5 + (1 / 585) * h6 + (1 / 1170) * h7 + (1 / 585) * h8 + (7 / 1170) * h9 + (1 / 45) * h10 + (97 / 1170) * h11
  · norm_num [target, mass, Matrix.cons_val_succ]
    linear_combination (97 / 1170) * h0 + (181 / 585) * h1 + (1351 / 1170) * h2 + (181 / 585) * h3 + (97 / 1170) * h4 + (1 / 45) * h5 + (7 / 1170) * h6 + (1 / 585) * h7 + (1 / 1170) * h8 + (1 / 585) * h9 + (7 / 1170) * h10 + (1 / 45) * h11
  · norm_num [target, mass, Matrix.cons_val_succ]
    linear_combination (1 / 45) * h0 + (97 / 1170) * h1 + (181 / 585) * h2 + (1351 / 1170) * h3 + (181 / 585) * h4 + (97 / 1170) * h5 + (1 / 45) * h6 + (7 / 1170) * h7 + (1 / 585) * h8 + (1 / 1170) * h9 + (1 / 585) * h10 + (7 / 1170) * h11
  · norm_num [target, mass, Matrix.cons_val_succ]
    linear_combination (7 / 1170) * h0 + (1 / 45) * h1 + (97 / 1170) * h2 + (181 / 585) * h3 + (1351 / 1170) * h4 + (181 / 585) * h5 + (97 / 1170) * h6 + (1 / 45) * h7 + (7 / 1170) * h8 + (1 / 585) * h9 + (1 / 1170) * h10 + (1 / 585) * h11
  · norm_num [target, mass, Matrix.cons_val_succ]
    linear_combination (1 / 585) * h0 + (7 / 1170) * h1 + (1 / 45) * h2 + (97 / 1170) * h3 + (181 / 585) * h4 + (1351 / 1170) * h5 + (181 / 585) * h6 + (97 / 1170) * h7 + (1 / 45) * h8 + (7 / 1170) * h9 + (1 / 585) * h10 + (1 / 1170) * h11
  · norm_num [target, mass, Matrix.cons_val_succ]
    linear_combination (1 / 1170) * h0 + (1 / 585) * h1 + (7 / 1170) * h2 + (1 / 45) * h3 + (97 / 1170) * h4 + (181 / 585) * h5 + (1351 / 1170) * h6 + (181 / 585) * h7 + (97 / 1170) * h8 + (1 / 45) * h9 + (7 / 1170) * h10 + (1 / 585) * h11
  · norm_num [target, mass, Matrix.cons_val_succ]
    linear_combination (1 / 585) * h0 + (1 / 1170) * h1 + (1 / 585) * h2 + (7 / 1170) * h3 + (1 / 45) * h4 + (97 / 1170) * h5 + (181 / 585) * h6 + (1351 / 1170) * h7 + (181 / 585) * h8 + (97 / 1170) * h9 + (1 / 45) * h10 + (7 / 1170) * h11
  · norm_num [target, mass, Matrix.cons_val_succ]
    linear_combination (7 / 1170) * h0 + (1 / 585) * h1 + (1 / 1170) * h2 + (1 / 585) * h3 + (7 / 1170) * h4 + (1 / 45) * h5 + (97 / 1170) * h6 + (181 / 585) * h7 + (1351 / 1170) * h8 + (181 / 585) * h9 + (97 / 1170) * h10 + (1 / 45) * h11
  · norm_num [target, mass, Matrix.cons_val_succ]
    linear_combination (1 / 45) * h0 + (7 / 1170) * h1 + (1 / 585) * h2 + (1 / 1170) * h3 + (1 / 585) * h4 + (7 / 1170) * h5 + (1 / 45) * h6 + (97 / 1170) * h7 + (181 / 585) * h8 + (1351 / 1170) * h9 + (181 / 585) * h10 + (97 / 1170) * h11
  · norm_num [target, mass, Matrix.cons_val_succ]
    linear_combination (97 / 1170) * h0 + (1 / 45) * h1 + (7 / 1170) * h2 + (1 / 585) * h3 + (1 / 1170) * h4 + (1 / 585) * h5 + (7 / 1170) * h6 + (1 / 45) * h7 + (97 / 1170) * h8 + (181 / 585) * h9 + (1351 / 1170) * h10 + (181 / 585) * h11
  · norm_num [target, mass, Matrix.cons_val_succ]
    linear_combination (181 / 585) * h0 + (97 / 1170) * h1 + (1 / 45) * h2 + (7 / 1170) * h3 + (1 / 585) * h4 + (1 / 1170) * h5 + (1 / 585) * h6 + (7 / 1170) * h7 + (1 / 45) * h8 + (97 / 1170) * h9 + (181 / 585) * h10 + (1351 / 1170) * h11

/-- Distribution after exactly n proposal steps, starting at the identity. -/
def stepLaw : ℕ → Vector
  | 0 => fun i => if i = 0 then 1 else 0
  | n + 1 => walk (stepLaw n)

private theorem step_bounds (n : ℕ) (i : Vertex) : 0 ≤ stepLaw n i ∧ stepLaw n i ≤ 1 := by
  induction n generalizing i with
  | zero => simp only [stepLaw]; split <;> norm_num
  | succ n ih =>
    rcases ih (left i) with ⟨ha, hb⟩
    rcases ih (right i) with ⟨hc, hd⟩
    simp only [stepLaw, walk]
    constructor <;> linarith

def stoppedTerm (i : Vertex) (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1) * stepLaw n i

private theorem stopped_summable (i : Vertex) : Summable (stoppedTerm i) := by
  apply Summable.of_nonneg_of_le (f := fun n : ℕ => (1 / 2 : ℝ) ^ n)
  · intro n
    exact mul_nonneg (by positivity) (step_bounds n i).1
  · intro n
    have hb := (step_bounds n i).2
    have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    unfold stoppedTerm
    rw [pow_succ]
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hb)]
  · apply summable_geometric_of_lt_one <;> norm_num

/-- The geometric mixture of every n-step law equals the exact target. -/
theorem stopped_series (i : Vertex) : HasSum (stoppedTerm i) (target i) := by
  let μ : Vector := fun j => ∑' n, stoppedTerm j n
  have hg : GeometricHalf μ := by
    intro j
    have ht (n : ℕ) : stoppedTerm j (n+1) =
        (1/4 : ℝ) * (stoppedTerm (left j) n + stoppedTerm (right j) n) := by
      simp only [stoppedTerm, stepLaw, walk, pow_succ]
      ring
    change (∑' n, stoppedTerm j n) = _
    rw [(stopped_summable j).tsum_eq_zero_add]
    simp_rw [ht]
    rw [tsum_mul_left, (stopped_summable (left j)).tsum_add (stopped_summable (right j))]
    unfold walk μ
    simp only [stoppedTerm, stepLaw, zero_add, pow_one]
    split <;> ring
  have he := congrFun (target_unique μ hg) i
  exact he ▸ (stopped_summable i).hasSum

/-- Metropolis acceptance applied separately to the two proposed neighbors. -/
noncomputable def chain (μ : Vector) (v : Vector) (i : Vertex) : ℝ :=
  v i + (min 1 (μ (left i) / μ i) * (v (left i) - v i) +
    min 1 (μ (right i) / μ i) * (v (right i) - v i)) / 2

def uniform (_ : Vertex) : ℝ := 1 / 12

theorem uniform_chain (v : Vector) : chain uniform v = walk v := by
  funext i
  norm_num [chain, uniform, walk]
  ring

/-- Positive Metropolis targets have only constant observables at eigenvalue one. -/
theorem unit_eigenspace {μ : Vector} (hμ : ∀ i, 0 < μ i) (v : Vector) :
    chain μ v = v ↔ ∃ c : ℝ, ∀ i, v i = c := by
  constructor
  · intro hv
    obtain ⟨j, hj⟩ := Finite.exists_max v
    have step (i : Vertex) (hi : v i = v j) : v (right i) = v j := by
      have h := congrFun hv i
      change v i + (min 1 (μ (left i) / μ i) * (v (left i) - v i) +
        min 1 (μ (right i) / μ i) * (v (right i) - v i)) / 2 = v i at h
      rw [hi] at h
      have ha : 0 < min 1 (μ (left i) / μ i) := lt_min (by norm_num) (div_pos (hμ _) (hμ _))
      have hb : 0 < min 1 (μ (right i) / μ i) := lt_min (by norm_num) (div_pos (hμ _) (hμ _))
      apply le_antisymm (hj _)
      by_contra! hl
      have hneg := mul_neg_of_pos_of_neg hb (sub_neg.mpr hl)
      have hle := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (hj (left i)))
      linarith
    have h0 : v (j + 0) = v j := by simp
    have h1 : v (j + 1) = v j := by
      simpa only [right, add_assoc, show (0 : Vertex) + 1 = 1 by decide] using step _ h0
    have h2 : v (j + 2) = v j := by
      simpa only [right, add_assoc, show (1 : Vertex) + 1 = 2 by decide] using step _ h1
    have h3 : v (j + 3) = v j := by
      simpa only [right, add_assoc, show (2 : Vertex) + 1 = 3 by decide] using step _ h2
    have h4 : v (j + 4) = v j := by
      simpa only [right, add_assoc, show (3 : Vertex) + 1 = 4 by decide] using step _ h3
    have h5 : v (j + 5) = v j := by
      simpa only [right, add_assoc, show (4 : Vertex) + 1 = 5 by decide] using step _ h4
    have h6 : v (j + 6) = v j := by
      simpa only [right, add_assoc, show (5 : Vertex) + 1 = 6 by decide] using step _ h5
    have h7 : v (j + 7) = v j := by
      simpa only [right, add_assoc, show (6 : Vertex) + 1 = 7 by decide] using step _ h6
    have h8 : v (j + 8) = v j := by
      simpa only [right, add_assoc, show (7 : Vertex) + 1 = 8 by decide] using step _ h7
    have h9 : v (j + 9) = v j := by
      simpa only [right, add_assoc, show (8 : Vertex) + 1 = 9 by decide] using step _ h8
    have h10 : v (j + 10) = v j := by
      simpa only [right, add_assoc, show (9 : Vertex) + 1 = 10 by decide] using step _ h9
    have h11 : v (j + 11) = v j := by
      simpa only [right, add_assoc, show (10 : Vertex) + 1 = 11 by decide] using step _ h10
    refine ⟨v j, fun i => ?_⟩
    have reach : ∀ k : Vertex, v (j+k) = v j := by intro k; fin_cases k <;> assumption
    simpa only [add_comm j, sub_add_cancel] using reach (i-j)
  · rintro ⟨c, hc⟩
    funext i
    simp [chain, hc]


/-- The real eigenvalues other than the unit eigenvalue. -/
def subSpectrum (T : Vector → Vector) : Set ℝ :=
  {x | x ≠ 1 ∧ ∃ v : Vector, (∃ i, v i ≠ 0) ∧ ∀ i, T v i = x * v i}

noncomputable def relaxation (T : Vector → Vector) : ℝ := 1 / (1 - sSup (subSpectrum T))

private def halfEven (x : ℝ) : ℝ := 138142408768 * x ^ 6 - 198452523024 * x ^ 5 + 43029400108 * x ^ 4 + 37898830689 * x ^ 3 - 13189878243 * x ^ 2 - 61811068 * x + 110747930
private def halfOdd (x : ℝ) : ℝ := 102251968 * x ^ 5 - 174291440 * x ^ 4 + 90415172 * x ^ 3 - 11841121 * x ^ 2 - 1235698 * x + 115330
private theorem halfEven_pos (x : ℝ) (hx : (171 / 200) ≤ x) : 0 < halfEven x := by
  let t := x - (171 / 200)
  have ht : 0 ≤ t := sub_nonneg.mpr hx
  have H : halfEven x = 138142408768 * t ^ 6 + 12755450848896 * t ^ 5 / 25 + 88678522465601 * t ^ 4 / 125 + 1441171257321216 * t ^ 3 / 3125 + 698589441254462391 * t ^ 2 / 5000000 + 5164254335829991267 * t / 312500000 + 389852815202848949927 / 1000000000000 := by unfold halfEven t; ring
  rw [H]
  positivity
private theorem halfOdd_pos (x : ℝ) (hx : (171 / 200) ≤ x) : 0 < halfOdd x := by
  let t := x - (171 / 200)
  have ht : 0 ≤ t := sub_nonneg.mpr hx
  have H : halfOdd x = 102251968 * t ^ 5 + 1314178616 * t ^ 4 / 5 + 30228237034 * t ^ 3 / 125 + 1183839557257 * t ^ 2 / 12500 + 71361284529547 * t / 5000000 + 2467691826896387 / 5000000000 := by unfold halfOdd t; ring
  rw [H]
  positivity
private theorem half_upper {x : ℝ} (h : x ∈ subSpectrum (chain target)) : x < (171 / 200) := by
  obtain ⟨hx, v, ⟨i, hi⟩, hv⟩ := h
  by_contra! hcut
  have h0 : (989 / 1351) * v 0 + (181 / 1351) * v 1 + (181 / 1351) * v 11 = x * v 0 := by
    have H := hv (0 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    rw [neg_vertex] at H
    linarith only [H]
  have h1 : (1 / 2) * v 0 + (265 / 724) * v 1 + (97 / 724) * v 2 = x * v 1 := by
    have H := hv (1 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h2 : (1 / 2) * v 1 + (71 / 194) * v 2 + (13 / 97) * v 3 = x * v 2 := by
    have H := hv (2 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h3 : (1 / 2) * v 2 + (19 / 52) * v 3 + (7 / 52) * v 4 = x * v 3 := by
    have H := hv (3 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h4 : (1 / 2) * v 3 + (5 / 14) * v 4 + (1 / 7) * v 5 = x * v 4 := by
    have H := hv (4 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h5 : (1 / 2) * v 4 + (1 / 4) * v 5 + (1 / 4) * v 6 = x * v 5 := by
    have H := hv (5 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h6 : (1 / 2) * v 5 + (1 / 2) * v 7 = x * v 6 := by
    have H := hv (6 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h7 : (1 / 4) * v 6 + (1 / 4) * v 7 + (1 / 2) * v 8 = x * v 7 := by
    have H := hv (7 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h8 : (1 / 7) * v 7 + (5 / 14) * v 8 + (1 / 2) * v 9 = x * v 8 := by
    have H := hv (8 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h9 : (7 / 52) * v 8 + (19 / 52) * v 9 + (1 / 2) * v 10 = x * v 9 := by
    have H := hv (9 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h10 : (13 / 97) * v 9 + (71 / 194) * v 10 + (1 / 2) * v 11 = x * v 10 := by
    have H := hv (10 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h11 : (1 / 2) * v 0 + (97 / 724) * v 10 + (265 / 724) * v 11 = x * v 11 := by
    have H := hv (11 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have certEven : (x - 1) * halfEven x * v 0 = 0 := by
    unfold halfEven
    linear_combination (-138142408768 * x ^ 6 + 235467735440 * x ^ 5 - 87615295180 * x ^ 4 - 34235678841 * x ^ 3 + 22115722741 * x ^ 2 - 1750639310 * x - 156386356) * h0 + (-18507606208 * x ^ 5 + 24772557760 * x ^ 4 - 3910746092 * x ^ 3 - 4812394334 * x ^ 2 + 1297728732 * x + 3734754) * h1 + (-2479610224 * x ^ 4 + 2411489064 * x ^ 3 + 192442277 * x ^ 2 - 473442062 * x + 39169667) * h2 + (-332318896 * x ^ 3 + 201765044 * x ^ 2 + 77145458 * x - 29671330) * h3 + (-44735236 * x ^ 2 + 11183809 * x + 11183809) * h4 + (-6390748 * x) * h5 + (-3195374) * h6 + (-6390748 * x) * h7 + (-44735236 * x ^ 2 + 11183809 * x + 11183809) * h8 + (-332318896 * x ^ 3 + 201765044 * x ^ 2 + 77145458 * x - 29671330) * h9 + (-2479610224 * x ^ 4 + 2411489064 * x ^ 3 + 192442277 * x ^ 2 - 473442062 * x + 39169667) * h10 + (-18507606208 * x ^ 5 + 24772557760 * x ^ 4 - 3910746092 * x ^ 3 - 4812394334 * x ^ 2 + 1297728732 * x + 3734754) * h11
  have certOdd : halfOdd x * (v 1 - v 11) = 0 := by
    unfold halfOdd
    linear_combination (-102251968 * x ^ 4 + 136864960 * x ^ 3 - 47169324 * x ^ 2 + 1237678 * x + 507886) * h1 + (-13699504 * x ^ 3 + 13323144 * x ^ 2 - 2361659 * x - 141135) * h2 + (-1836016 * x ^ 2 + 1114724 * x - 32786) * h3 + (61789 - 247156 * x) * h4 + (-35308) * h5 + (35308) * h7 + (247156 * x - 61789) * h8 + (1836016 * x ^ 2 - 1114724 * x + 32786) * h9 + (13699504 * x ^ 3 - 13323144 * x ^ 2 + 2361659 * x + 141135) * h10 + (102251968 * x ^ 4 - 136864960 * x ^ 3 + 47169324 * x ^ 2 - 1237678 * x - 507886) * h11
  have z0 : v 0 = 0 := (mul_eq_zero.mp certEven).resolve_left (mul_ne_zero (sub_ne_zero.mpr hx) (ne_of_gt (halfEven_pos x hcut)))
  have hdiff := (mul_eq_zero.mp certOdd).resolve_left (ne_of_gt (halfOdd_pos x hcut))
  rw [z0] at h0
  have z1 : v 1 = 0 := by linarith only [hdiff,h0]
  rw [z0, z1] at h1
  have z2 : v 2 = 0 := by linarith only [h1]
  rw [z1, z2] at h2
  have z3 : v 3 = 0 := by linarith only [h2]
  rw [z2, z3] at h3
  have z4 : v 4 = 0 := by linarith only [h3]
  rw [z3, z4] at h4
  have z5 : v 5 = 0 := by linarith only [h4]
  rw [z4, z5] at h5
  have z6 : v 6 = 0 := by linarith only [h5]
  rw [z5, z6] at h6
  have z7 : v 7 = 0 := by linarith only [h6]
  rw [z6, z7] at h7
  have z8 : v 8 = 0 := by linarith only [h7]
  rw [z7, z8] at h8
  have z9 : v 9 = 0 := by linarith only [h8]
  rw [z8, z9] at h9
  have z10 : v 10 = 0 := by linarith only [h9]
  rw [z9, z10] at h10
  have z11 : v 11 = 0 := by linarith only [h10]
  fin_cases i <;> contradiction
private def baseEven (x : ℝ) : ℝ := 16 * x ^ 6 + 16 * x ^ 5 - 16 * x ^ 4 - 16 * x ^ 3 + 3 * x ^ 2 + 3 * x
private def baseOdd (x : ℝ) : ℝ := 16 * x ^ 5 - 16 * x ^ 3 + 3 * x
private theorem baseOdd_pos (x : ℝ) (hx : Real.sqrt 3 / 2 < x) : 0 < baseOdd x := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hn := Real.sqrt_nonneg 3
  have h1 : 0 < 2*x - 1 := by nlinarith
  have h2 : 0 < 2*x + 1 := by linarith
  have h3 : 0 < 4*x^2 - 3 := by
    nlinarith [mul_pos (show 0 < 2*x - Real.sqrt 3 by linarith)
      (show 0 < 2*x + Real.sqrt 3 by linarith)]
  have h0 : 0 < x := by linarith
  have he : baseOdd x = x * (2*x-1) * (2*x+1) * (4*x^2-3) := by unfold baseOdd; ring
  rw [he]
  positivity

private theorem baseEven_pos (x : ℝ) (hx : Real.sqrt 3 / 2 < x) : 0 < baseEven x := by
  have h := baseOdd_pos x hx
  have hn := Real.sqrt_nonneg 3
  have he : baseEven x = (x+1) * baseOdd x := by unfold baseEven baseOdd; ring
  rw [he]
  exact mul_pos (by linarith) h

private theorem base_upper {x : ℝ} (h : x ∈ subSpectrum walk) : x ≤ Real.sqrt 3 / 2 := by
  obtain ⟨hx, v, ⟨i, hi⟩, hv⟩ := h
  by_contra! hcut
  have h0 : (1 / 2) * v 1 + (1 / 2) * v 11 = x * v 0 := by
    have H := hv (0 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    rw [neg_vertex] at H
    linarith only [H]
  have h1 : (1 / 2) * v 0 + (1 / 2) * v 2 = x * v 1 := by
    have H := hv (1 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h2 : (1 / 2) * v 1 + (1 / 2) * v 3 = x * v 2 := by
    have H := hv (2 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h3 : (1 / 2) * v 2 + (1 / 2) * v 4 = x * v 3 := by
    have H := hv (3 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h4 : (1 / 2) * v 3 + (1 / 2) * v 5 = x * v 4 := by
    have H := hv (4 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h5 : (1 / 2) * v 4 + (1 / 2) * v 6 = x * v 5 := by
    have H := hv (5 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h6 : (1 / 2) * v 5 + (1 / 2) * v 7 = x * v 6 := by
    have H := hv (6 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h7 : (1 / 2) * v 6 + (1 / 2) * v 8 = x * v 7 := by
    have H := hv (7 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h8 : (1 / 2) * v 7 + (1 / 2) * v 9 = x * v 8 := by
    have H := hv (8 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h9 : (1 / 2) * v 8 + (1 / 2) * v 10 = x * v 9 := by
    have H := hv (9 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h10 : (1 / 2) * v 9 + (1 / 2) * v 11 = x * v 10 := by
    have H := hv (10 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have h11 : (1 / 2) * v 0 + (1 / 2) * v 10 = x * v 11 := by
    have H := hv (11 : Vertex)
    norm_num [chain, target, mass, walk, left, right, Matrix.cons_val_succ, Fin.reduceFinMk, neg_vertex] at H
    linarith only [H]
  have certEven : (x - 1) * baseEven x * v 0 = 0 := by
    unfold baseEven
    linear_combination (-16 * x ^ 6 + 24 * x ^ 4 - 9 * x ^ 2 + 1 / 2) * h0 + (-8 * x ^ 5 + 10 * x ^ 3 - 5 * x / 2) * h1 + (-4 * x ^ 4 + 4 * x ^ 2 - 1 / 2) * h2 + (-2 * x ^ 3 + 3 * x / 2) * h3 + (1 / 2 - x ^ 2) * h4 + (-x / 2) * h5 + (-1 / 2) * h6 + (-x / 2) * h7 + (1 / 2 - x ^ 2) * h8 + (-2 * x ^ 3 + 3 * x / 2) * h9 + (-4 * x ^ 4 + 4 * x ^ 2 - 1 / 2) * h10 + (-8 * x ^ 5 + 10 * x ^ 3 - 5 * x / 2) * h11
  have certOdd : baseOdd x * (v 1 - v 11) = 0 := by
    unfold baseOdd
    linear_combination (-16 * x ^ 4 + 12 * x ^ 2 - 1) * h1 + (-8 * x ^ 3 + 4 * x) * h2 + (1 - 4 * x ^ 2) * h3 + (-2 * x) * h4 + (-1) * h5 + (1) * h7 + (2 * x) * h8 + (4 * x ^ 2 - 1) * h9 + (8 * x ^ 3 - 4 * x) * h10 + (16 * x ^ 4 - 12 * x ^ 2 + 1) * h11
  have z0 : v 0 = 0 := (mul_eq_zero.mp certEven).resolve_left (mul_ne_zero (sub_ne_zero.mpr hx) (ne_of_gt (baseEven_pos x hcut)))
  have hdiff := (mul_eq_zero.mp certOdd).resolve_left (ne_of_gt (baseOdd_pos x hcut))
  rw [z0] at h0
  have z1 : v 1 = 0 := by linarith only [hdiff,h0]
  rw [z0, z1] at h1
  have z2 : v 2 = 0 := by linarith only [h1]
  rw [z1, z2] at h2
  have z3 : v 3 = 0 := by linarith only [h2]
  rw [z2, z3] at h3
  have z4 : v 4 = 0 := by linarith only [h3]
  rw [z3, z4] at h4
  have z5 : v 5 = 0 := by linarith only [h4]
  rw [z4, z5] at h5
  have z6 : v 6 = 0 := by linarith only [h5]
  rw [z5, z6] at h6
  have z7 : v 7 = 0 := by linarith only [h6]
  rw [z6, z7] at h7
  have z8 : v 8 = 0 := by linarith only [h7]
  rw [z7, z8] at h8
  have z9 : v 9 = 0 := by linarith only [h8]
  rw [z8, z9] at h9
  have z10 : v 10 = 0 := by linarith only [h9]
  rw [z9, z10] at h10
  have z11 : v 11 = 0 := by linarith only [h10]
  fin_cases i <;> contradiction
private theorem half_witness (x : ℝ) (hx : x < 1) (hp : halfOdd x = 0) : x ∈ subSpectrum (chain target) := by
  let v : Vector := ![0, 1, 724 * x / 97 - 265 / 97, 724 * x ^ 2 / 13 - 51407 * x / 1261 + 4703 / 1261, 2896 * x ^ 3 / 7 - 4007496 * x ^ 2 / 8827 + 139511 * x / 1261 + 213 / 8827, 2896 * x ^ 4 - 37182112 * x ^ 3 / 8827 + 15134193 * x ^ 2 / 8827 - 168640 * x / 1261 - 115756 / 8827, 0, -2896 * x ^ 4 + 37182112 * x ^ 3 / 8827 - 15134193 * x ^ 2 / 8827 + 168640 * x / 1261 + 115756 / 8827, -2896 * x ^ 3 / 7 + 4007496 * x ^ 2 / 8827 - 139511 * x / 1261 - 213 / 8827, -724 * x ^ 2 / 13 + 51407 * x / 1261 - 4703 / 1261, 265 / 97 - 724 * x / 97, -1]
  refine ⟨ne_of_lt hx, v, ⟨1, by norm_num [v]⟩, ?_⟩
  intro i
  unfold halfOdd at hp
  fin_cases i
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    ring
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    ring
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    ring
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    ring
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    linear_combination ((-1 / 35308)) * hp
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    linear_combination ((1 / 35308)) * hp
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    ring
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    ring
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    ring
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    ring
private theorem base_witness (x : ℝ) (hx : x < 1) (hp : baseOdd x = 0) : x ∈ subSpectrum (walk) := by
  let v : Vector := ![0, 1, 2 * x, 4 * x ^ 2 - 1, 8 * x ^ 3 - 4 * x, 16 * x ^ 4 - 12 * x ^ 2 + 1, 0, -16 * x ^ 4 + 12 * x ^ 2 - 1, -8 * x ^ 3 + 4 * x, 1 - 4 * x ^ 2, -2 * x, -1]
  refine ⟨ne_of_lt hx, v, ⟨1, by norm_num [v]⟩, ?_⟩
  intro i
  unfold baseOdd at hp
  fin_cases i
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    ring
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    ring
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    ring
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    linear_combination (-1) * hp
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    linear_combination (1) * hp
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    ring
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    ring
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    ring
  · norm_num [v, chain, target, mass, walk, left, right, Fin.reduceFinMk, Matrix.cons_val_succ]
    ring

private theorem half_nonempty : (subSpectrum (chain target)).Nonempty := by
  have hcont : Continuous halfOdd := by unfold halfOdd; fun_prop
  have h := intermediate_value_Icc (show (4 / 5 : ℝ) ≤ 171 / 200 by norm_num) hcont.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (halfOdd (4 / 5)) (halfOdd (171 / 200)) := by
    constructor <;> norm_num [halfOdd]
  obtain ⟨x, hx, he⟩ := h h0
  exact ⟨x, half_witness x (lt_of_le_of_lt hx.2 (by norm_num)) he⟩

private theorem walk_witness : Real.sqrt 3 / 2 ∈ subSpectrum walk := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hpos := Real.sqrt_nonneg 3
  apply base_witness
  · nlinarith
  · unfold baseOdd
    linear_combination ((Real.sqrt 3) ^ 3 / 2 - (Real.sqrt 3) / 2) * hsq


/-- The transition rule acts linearly on real observables. -/
def transition (μ : Vector) : Module.End ℝ Vector where
  toFun := chain μ
  map_add' f g := by ext i; simp [chain]; ring
  map_smul' a f := by ext i; simp [chain]; ring

private theorem finite_subSpectrum (μ : Vector) : (subSpectrum (chain μ)).Finite := by
  apply (transition μ).finite_hasEigenvalue.subset
  intro x hx
  obtain ⟨_, v, ⟨i, hi⟩, h⟩ := hx
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr (funext h), ?_⟩
  intro hf
  exact hi (congrFun hf i)

/-- Both spectral suprema in the relaxation comparison are attained eigenvalues. -/
theorem spectral_maxima :
    IsGreatest (subSpectrum (chain target)) (sSup (subSpectrum (chain target))) ∧
    IsGreatest (subSpectrum (chain uniform)) (sSup (subSpectrum (chain uniform))) := by
  constructor
  · exact half_nonempty.isGreatest_csSup (finite_subSpectrum target)
  · apply Set.Nonempty.isGreatest_csSup _ (finite_subSpectrum uniform)
    rw [show chain uniform = walk from funext uniform_chain]
    exact ⟨_, walk_witness⟩


theorem uniform_second_eigenvalue : sSup (subSpectrum (chain uniform)) = Real.sqrt 3 / 2 := by
  rw [show chain uniform = walk from funext uniform_chain]
  exact IsGreatest.csSup_eq ⟨walk_witness, fun _ hx => base_upper hx⟩

theorem relaxation_bracket :
    relaxation (chain target) < 200 / 29 ∧ 200 / 29 < relaxation (chain uniform) ∧
    relaxation (chain uniform) = 1 / (1 - Real.sqrt 3 / 2) := by
  have hh := half_upper spectral_maxima.1.1
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hn := Real.sqrt_nonneg 3
  have hslt : Real.sqrt 3 / 2 < 1 := by nlinarith
  have hsep : (171 / 200 : ℝ) < Real.sqrt 3 / 2 := by nlinarith
  unfold relaxation
  rw [uniform_second_eigenvalue]
  refine ⟨?_, ?_, rfl⟩
  · rw [show (200 / 29 : ℝ) = 1 / (1 - 171/200) by norm_num]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · rw [show (200 / 29 : ℝ) = 1 / (1 - 171/200) by norm_num]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

theorem reverse_relaxation : relaxation (chain target) < relaxation (chain uniform) :=
  relaxation_bracket.1.trans relaxation_bracket.2.1

end
end Cycle12

/-! ## Axiom audit -/

#print axioms CatMouse.simple_undirected
#print axioms CatMouse.legal_move
#print axioms CatMouse.P_nonneg
#print axioms CatMouse.P_sum
#print axioms CatMouse.stationary_pos
#print axioms CatMouse.stationary_sum
#print axioms CatMouse.detailed_balance
#print axioms CatMouse.invariant
#print axioms CatMouse.H_nonneg
#print axioms CatMouse.H_le_max
#print axioms CatMouse.H_attains_max
#print axioms CatMouse.H_firstStep
#print axioms CatMouse.firstStep_unique
#print axioms CatMouse.connected
#print axioms CatMouse.survives_nonneg
#print axioms CatMouse.cappedMean_succ
#print axioms CatMouse.cappedMean_bound
#print axioms CatMouse.static_mean_hasSum
#print axioms CatMouse.static_mean
#print axioms CatMouse.static_survival_integral
#print axioms CatMouse.poisson_gain_positive
#print axioms CatMouse.pathMass_nonneg
#print axioms CatMouse.pathMass_total
#print axioms CatMouse.pathExpectation_zero
#print axioms CatMouse.pathExpectation_succ
#print axioms CatMouse.payoff_pathExpectation
#print axioms CatMouse.survives_pathExpectation
#print axioms CatMouse.wait_decomposition
#print axioms CatMouse.switch_gain_identity
#print axioms CatMouse.moving_beats_static
#print axioms CatMouse.preSwitchTime_survival_integral
#print axioms CatMouse.continuation_by_endpoint
#print axioms CatMouse.meetingMean_survival_integrals
#print axioms CatMouse.graph_degree
#print axioms CatMouse.total_degree
#print axioms CatMouse.walk_support
#print axioms CatMouse.stationary_hiding_optimum
#print axioms CatMouse.stationary_hiding_bound
#print axioms CatMouse.static_optimum
#print axioms CatMouse.moving_beats_every_hide
#print axioms CatMouse.stationary_move_below_optimum
#print axioms CompleteWalk.target_iff
#print axioms CompleteWalk.metropolis_action
#print axioms CompleteWalk.spectrum
#print axioms CompleteWalk.top_simple
#print axioms CompleteWalk.second_is_greatest
#print axioms CompleteWalk.relaxation_eq
#print axioms CompleteWalk.strictly_increasing
#print axioms CompleteWalk.half_ratio
#print axioms CompleteWalk.ratio_unbounded
#print axioms CompleteWalk.geometric_series
#print axioms CompleteWalk.contrast_coordinates
#print axioms CompleteWalk.complete_graph_exact
#print axioms CompleteWalk.cayley_proposal_eq
#print axioms CompleteWalk.cyclic_metropolis_eq
#print axioms Cycle12.target_probability
#print axioms Cycle12.target_geometric
#print axioms Cycle12.target_unique
#print axioms Cycle12.stopped_series
#print axioms Cycle12.uniform_chain
#print axioms Cycle12.unit_eigenspace
#print axioms Cycle12.spectral_maxima
#print axioms Cycle12.uniform_second_eigenvalue
#print axioms Cycle12.relaxation_bracket
#print axioms Cycle12.reverse_relaxation

