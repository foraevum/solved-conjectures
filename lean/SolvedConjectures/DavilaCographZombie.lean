module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

/-!
# Zombie damage on cographs

The cotree alternates disjoint unions and complete joins. The survivor reachability
predicate scores a vertex on departure and quantifies over every geodesic pursuit
move. A large child admits a fresh response. In a small child the survivor can
force the zombie to leave immediately by separating the players across a union.

Write D for the damaged set and k for the target. A child H is large when
twice its deficit minus twice its number of damaged vertices is at least the
remaining score. At a join satisfying the pair budget, two distinct children
cannot both be small. An exit after new damage restarts the outer induction.
Without new damage an exit from a small child either leaves the entire join or
enters a large child. The proof therefore handles repeated positions without a
cutoff on the duration of a play.

Reference: Randy Davila, *The Zombie Damage Number of a Graph*, arXiv:2607.16382,
Proposition 9 and Conjecture 20.
-/
public section

namespace DavilaCographZombie

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

def Safe (z r : V) : Prop := z ≠ r ∧ ¬ G.Adj z r

def SurvivorMove (r x : V) : Prop := r = x ∨ G.Adj r x

/-- With the players at distance two, the legal geodesic steps are exactly
the common neighbors. Adjacent players are captured before a point is scored. -/
inductive Forces (k : ℕ) : Finset V → V → V → Prop
  | scored {D z r} (h : k ≤ D.card) : Forces k D z r
  | step {D z r} (safe : Safe G z r)
      (choose : ∀ w, G.Adj z w → G.Adj w r → { x // SurvivorMove G r x })
      (next : ∀ w h₁ h₂, Forces k (insert r D) w (choose w h₁ h₂).val) : Forces k D z r

theorem Forces.round {G : SimpleGraph V} {k : ℕ} {D : Finset V} {z r : V} (safe : Safe G z r)
    (replies : ∀ w, G.Adj z w → G.Adj w r →
      ∃ x, SurvivorMove G r x ∧ Forces G k (insert r D) w x) : Forces G k D z r := by
  classical
  exact .step safe (fun w h₁ h₂ =>
    ⟨(replies w h₁ h₂).choose,(replies w h₁ h₂).choose_spec.1⟩)
    (fun w h₁ h₂ => (replies w h₁ h₂).choose_spec.2)

def CanForce (k : ℕ) : Prop := ∀ z, ∃ r, Forces G k ∅ z r

noncomputable def StrictNon (S : Finset V) (z : V) : Finset V := by
  classical
  exact S.filter (Safe G z)

omit [DecidableEq V] in
@[simp] theorem mem_strictNon {G : SimpleGraph V} {S : Finset V} {z r : V} :
    r ∈ StrictNon G S z ↔ r ∈ S ∧ Safe G z r := by classical simp [StrictNon]

noncomputable def deficit (S : Finset V) : ℕ :=
  if h : S.Nonempty then S.inf' h (fun z => (StrictNon G S z).card) else 0

omit [DecidableEq V] in
theorem deficit_le {S : Finset V} {z : V} (hz : z ∈ S) :
    deficit G S ≤ (StrictNon G S z).card := by
  rw [deficit, dite_eq_left ⟨z,hz⟩]
  exact inf'_le _ hz

omit [DecidableEq V] in
theorem deficit_attained {S : Finset V} (h : S.Nonempty) :
    ∃ z ∈ S, (StrictNon G S z).card = deficit G S := by
  rw [deficit, dite_eq_left h]
  obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_inf' h (fun z => (StrictNon G S z).card)
  exact ⟨x,hx,he.symm⟩

/-- Degree measured inside the induced subgraph on S. -/
noncomputable def internalDegree (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ := by
  classical exact ((S.erase v).filter (G.Adj v)).card

/-- The equivalent order-minus-maximum-degree form of Davila's deficit. -/
theorem deficit_eq_order_sub_maxDegree {S : Finset V} (hs : S.Nonempty) :
    deficit G S = S.card - 1 - S.sup (internalDegree G S) := by
  classical
  have balance (v : V) (hv : v ∈ S) :
      internalDegree G S v + (StrictNon G S v).card + 1 = S.card := by
    have rest : (S.erase v).filter (fun w => ¬ G.Adj v w) = StrictNon G S v := by
      ext w
      simp only [mem_filter,mem_erase,mem_strictNon,Safe]
      grind
    have h := Finset.card_filter_add_card_filter_not (s := S.erase v) (G.Adj v)
    rw [rest] at h
    unfold internalDegree
    rw [h, Finset.card_erase_add_one hv]
  obtain ⟨v,hv,mind⟩ := deficit_attained G hs
  obtain ⟨u,hu,maxd⟩ := Finset.exists_mem_eq_sup S hs (internalDegree G S)
  have low := deficit_le G hu
  have high := Finset.le_sup (f := internalDegree G S) hv
  have := balance u hu
  have := balance v hv
  omega

/-- A partition together with the graph operation on its distinct parts. -/
structure Split (join : Bool) (S : Finset V) where
  parts : Finset (Finset V)
  many : 1 < parts.card
  nonempty : ∀ H ∈ parts, H.Nonempty
  sub : ∀ H ∈ parts, H ⊆ S
  covers : ∀ v ∈ S, ∃ H ∈ parts, v ∈ H
  disjoint : ∀ A ∈ parts, ∀ B ∈ parts, A ≠ B → Disjoint A B
  cross : ∀ A ∈ parts, ∀ B ∈ parts, A ≠ B → ∀ a ∈ A, ∀ b ∈ B,
    (G.Adj a b ↔ join = true)

/-- Reduced cotrees. The empty root represents the null graph. Every internal node
has at least two nonempty children, and a singleton is a leaf at either parity. -/
inductive Cotree : Bool → Finset V → Prop
  | empty (b : Bool) : Cotree b ∅
  | leaf (b : Bool) (v : V) : Cotree b {v}
  | node {b S} (P : Split G b S)
      (children : ∀ H ∈ P.parts, Cotree (!b) H) : Cotree b S

namespace Split

variable {G} {b : Bool} {S : Finset V} (P : Split G b S)

theorem other {A : Finset V} (_ha : A ∈ P.parts) : ∃ B ∈ P.parts, B ≠ A := by
  by_contra! hn
  have hsub : P.parts ⊆ {A} := fun B hB => Finset.mem_singleton.mpr (hn B hB)
  have hc := Finset.card_le_card hsub
  simp at hc
  exact (Nat.not_lt_of_le hc) P.many

theorem sep {A B : Finset V} (ha : A ∈ P.parts) (hb : B ∈ P.parts)
    {v : V} (hv : v ∈ A) (hv' : v ∈ B) : A = B := by
  by_contra h
  exact Finset.disjoint_left.mp (P.disjoint _ ha _ hb h) hv hv'

omit [DecidableEq V] in
theorem cross_out {A : Finset V} (hA : A ∈ P.parts)
    {r w : V} (hr : r ∈ A) (hw : w ∈ S) (hout : w ∉ A) :
    G.Adj r w ↔ b = true := by
  obtain ⟨B,hB,hwB⟩ := P.covers w hw
  exact P.cross _ hA _ hB (fun h => hout (h ▸ hwB)) _ hr _ hwB

theorem common_out (U : Split G false S) {A : Finset V} (hA : A ∈ U.parts)
    {z r w : V} (hz : z ∈ A) (hr : r ∈ S) (hrA : r ∉ A)
    (hzw : G.Adj z w) (hwr : G.Adj w r) : w ∉ S := by
  intro hw
  by_cases hwA : w ∈ A
  · simpa using (U.cross_out hA hwA hr hrA).mp hwr
  · simpa using (U.cross_out hA hz hw hwA).mp hzw

theorem deficit_union_le (U : Split G false S) {A : Finset V} (hA : A ∈ U.parts) :
    deficit G S ≤ (S \ A).card + deficit G A := by
  classical
  obtain ⟨x,hx,eq⟩ := deficit_attained G (U.nonempty _ hA)
  have hsub : StrictNon G S x ⊆ (S \ A) ∪ StrictNon G A x := by
    intro y hy
    obtain ⟨hyS,hs⟩ := mem_strictNon.mp hy
    by_cases hyA : y ∈ A <;> simp [hyA,hyS,hs]
  exact (deficit_le G (U.sub _ hA hx)).trans <|
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans_eq (by rw [eq]))

theorem non_join (J : Split G true S) {H : Finset V} (hH : H ∈ J.parts)
    {z : V} (hz : z ∈ H) : StrictNon G S z = StrictNon G H z := by
  ext r
  simp only [mem_strictNon]
  constructor
  · rintro ⟨hr,hs⟩
    refine ⟨?_,hs⟩
    by_contra hn
    exact hs.2 ((J.cross_out hH hz hr hn).mpr rfl)
  · exact fun ⟨hr,hs⟩ => ⟨J.sub _ hH hr,hs⟩

theorem deficit_join_le (J : Split G true S) {H : Finset V} (hH : H ∈ J.parts) :
    deficit G S ≤ deficit G H := by
  obtain ⟨x,hx,eq⟩ := deficit_attained G (J.nonempty _ hH)
  simpa [J.non_join hH hx,eq] using deficit_le G (J.sub _ hH hx)

end Split

variable {G} {k : ℕ}

/-- A reply after the point at the survivor's previous vertex has scored. -/
private def Reply (G : SimpleGraph V) (k : ℕ) (D : Finset V) (w r : V) : Prop :=
  ∃ x, SurvivorMove G r x ∧ Forces G k D w x

private def Entry (G : SimpleGraph V) (k : ℕ) (D H : Finset V) (w : V) : Prop :=
  ∃ x ∈ H, Forces G k D w x

private def Outside (G : SimpleGraph V) (k : ℕ) (D S : Finset V) : Prop :=
  ∀ E, D ⊆ E → ∀ r ∈ S, ∀ w ∉ S, G.Adj w r → Reply G k E w r

private def AfterGrowth (G : SimpleGraph V) (k : ℕ) (D S : Finset V) : Prop :=
  ∀ E, D ⊂ E → ∀ r ∈ S, ∀ w ∉ S, G.Adj w r → Reply G k E w r

private def Large (G : SimpleGraph V) (k : ℕ) (D H : Finset V) : Prop :=
  k + 2 * (D ∩ H).card ≤ D.card + 2 * deficit G H

private def Budget {S : Finset V} (J : Split G true S) (k : ℕ) (D : Finset V) : Prop :=
  (∀ H ∈ J.parts, 0 < deficit G H) ∧
    ∀ A ∈ J.parts, ∀ B ∈ J.parts, A ≠ B →
      k + (D ∩ S).card ≤ D.card + deficit G A + deficit G B

private def JoinStrategy (G : SimpleGraph V) (k : ℕ) (D : Finset V) : Prop :=
  ∀ (S : Finset V) (J : Split G true S), (∀ H ∈ J.parts, Cotree G false H) →
    Budget J k D → Outside G k D S → ∀ H ∈ J.parts, ∀ w ∈ H, Entry G k D H w

private theorem budget_mono {S D E : Finset V} {J : Split G true S}
    (hb : Budget J k D) (h : D ⊆ E) : Budget J k E := by
  refine ⟨hb.1,fun A hA B hB hn => ?_⟩
  have := hb.2 A hA B hB hn
  have := Finset.card_le_card (Finset.sdiff_subset_sdiff_left (u := S) h)
  have := card_sdiff_add_card_inter D S
  have := card_sdiff_add_card_inter E S
  omega

private theorem reply_from_part {D S A : Finset V} {J : Split G true S}
    {r w : V} (hA : A ∈ J.parts) (hr : r ∈ S) (hra : r ∉ A)
    (e : Entry G k D A w) : Reply G k D w r := by
  obtain ⟨x,hx,win⟩ := e
  exact ⟨x,Or.inr ((J.cross_out hA hx hr hra).mpr rfl).symm,win⟩

/-- If the zombie leaves a child after new damage, restart at the new child
using induction on the remaining score. -/
private theorem growth_exit {D S : Finset V} (J : Split G true S)
    (kids : ∀ H ∈ J.parts, Cotree G false H)
    (hb : Budget J k D) (outer : AfterGrowth G k D S)
    (later : ∀ E, D ⊂ E → JoinStrategy G k E)
    {H : Finset V} (hH : H ∈ J.parts) : AfterGrowth G k D H := by
  intro E he r hr w hw adj
  by_cases hwS : w ∈ S
  · obtain ⟨A,hA,hwA⟩ := J.covers _ hwS
    have hra : r ∉ A := fun hrA => hw ((J.sep hH hA hr hrA).symm ▸ hwA)
    apply reply_from_part hA (J.sub _ hH hr) hra
    apply later E he S J kids (budget_mono hb he.le) _ A hA w hwA
    exact fun F hEF => outer F (lt_of_lt_of_le he hEF)
  · exact outer E he r (J.sub _ hH hr) w hwS adj

/-- At a large subtree, one can choose a new vertex and win if all exits
after growth have winning continuations. This induction descends the cotree. -/
private theorem fresh_entry {D : Finset V} (below : D.card < k)
    (later : ∀ E, D ⊂ E → JoinStrategy G k E)
    {b S} (tree : Cotree G b S) :
    Large G k D S → AfterGrowth G k D S → ∀ w ∈ S,
      ∃ x ∈ S, x ∉ D ∧ Forces G k D w x := by
  classical
  induction tree with
  | empty b => simp
  | leaf b v =>
    intro high ext w hw
    have h : StrictNon G {v} v = ∅ := by ext x; simp [Safe]; grind
    have := deficit_le G (Finset.mem_singleton_self v)
    rw [h,Finset.card_empty] at this
    unfold Large at high
    omega
  | @node b S P kids ih =>
    intro high ext w hw
    obtain ⟨A,hA,hwA⟩ := P.covers _ hw
    cases b with
    | false =>
      by_cases hf : ∃ x ∈ S \ A, x ∉ D
      · obtain ⟨x,hx,fresh⟩ := hf
        obtain ⟨hxS,hxA⟩ := Finset.mem_sdiff.mp hx
        refine ⟨x,hxS,fresh,.round ⟨fun e => hxA (e ▸ hwA),?_⟩ ?_⟩
        · exact fun h => Bool.noConfusion ((P.cross_out hA hwA hxS hxA).mp h)
        · intro z step1 step2
          exact ext _ (Finset.ssubset_insert fresh) x hxS z
            (P.common_out hA hwA hxS hxA step1 step2) step2
      · have hall : S \ A ⊆ D := fun x hx => by_contra fun hn => hf ⟨x,hx,hn⟩
        have eq : (D ∩ S) \ (D ∩ A) = S \ A := by
          ext x
          simp only [mem_sdiff,mem_inter]
          constructor
          · grind
          · rintro ⟨hx,hn⟩
            exact ⟨⟨hall (Finset.mem_sdiff.mpr ⟨hx,hn⟩),hx⟩,fun hh => hn hh.2⟩
        have sub := Finset.inter_subset_inter_left (s := D) (P.sub _ hA)
        have card := Finset.card_sdiff_add_card_eq_card sub
        rw [eq] at card
        have qa := P.deficit_union_le hA
        have ha : Large G k D A := by unfold Large at *; omega
        have outA : AfterGrowth G k D A := by
          intro E he r hr z hz adj
          apply ext _ he r (P.sub _ hA hr) z _ adj
          exact fun hzS => Bool.noConfusion ((P.cross_out hA hr hzS hz).mp adj.symm)
        obtain ⟨x,hx,fresh,win⟩ := ih _ hA ha outA w hwA
        exact ⟨x,P.sub _ hA hx,fresh,win⟩
    | true =>
      have hq := P.deficit_join_le hA
      have hc := Finset.card_le_card (Finset.inter_subset_inter_left (s := D) (P.sub _ hA))
      have ha : Large G k D A := by unfold Large at *; omega
      have hb : Budget P k D := by
        constructor
        · intro H hH
          have := P.deficit_join_le hH
          unfold Large at high
          omega
        · intro H hH B hB hn
          have := P.deficit_join_le hH
          have := P.deficit_join_le hB
          unfold Large at high
          omega
      obtain ⟨x,hx,fresh,win⟩ := ih _ hA ha (growth_exit P kids hb ext later hA) w hwA
      exact ⟨x,P.sub _ hA hx,fresh,win⟩

private theorem large_of_other_small {D S H A : Finset V} {J : Split G true S}
    (hb : Budget J k D) (hH : H ∈ J.parts) (hA : A ∈ J.parts) (hne : H ≠ A)
    (small : ¬ Large G k D H) : Large G k D A := by
  have dis : Disjoint (D ∩ H) (D ∩ A) :=
    (J.disjoint _ hH _ hA hne).mono (Finset.inter_subset_right) (Finset.inter_subset_right)
  have sub : (D ∩ H) ∪ (D ∩ A) ⊆ D ∩ S := by
    apply Finset.union_subset
    · exact inter_subset_inter_left (J.sub _ hH)
    · exact inter_subset_inter_left (J.sub _ hA)
  have hc := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at hc
  have := hb.2 H hH A hA hne
  unfold Large at *
  omega

/-- In a nontrivial union one can place the survivor across components from
the zombie. Every common neighbor then lies outside that union. -/
private theorem union_escape {H : Finset V} (tree : Cotree G false H)
    (pos : 0 < deficit G H) {w : V} (hw : w ∈ H) :
    ∃ r ∈ H, Safe G w r ∧ ∀ z, G.Adj w z → G.Adj z r → z ∉ H := by
  cases tree with
  | empty => simp at hw
  | leaf _ v =>
    have := deficit_le G (Finset.mem_singleton_self v)
    have h : StrictNon G {v} v = ∅ := by ext x; simp [Safe]; grind
    rw [h,Finset.card_empty] at this
    omega
  | node U kids =>
    obtain ⟨A,hA,hwA⟩ := U.covers _ hw
    obtain ⟨B,hB,hn⟩ := U.other hA
    obtain ⟨r,hr⟩ := U.nonempty _ hB
    have hrA : r ∉ A := fun hc => hn (U.sep hB hA hr hc)
    have hrS := U.sub _ hB hr
    refine ⟨r,hrS,⟨fun e => hrA (e ▸ hwA),?_⟩,fun z => U.common_out hA hwA hrS hrA⟩
    exact fun h => Bool.noConfusion ((U.cross_out hA hwA hrS hrA).mp h)

private theorem all_join_strategies (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    JoinStrategy G k D := by
  classical
  suffices ∀ n, ∀ E : Finset V, k - E.card = n → JoinStrategy G k E from this _ D rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D rank S J kids hb outer H hH w hw
    by_cases reached : k ≤ D.card
    · exact ⟨w,hw,.scored reached⟩
    have below : D.card < k := by omega
    have later : ∀ E, D ⊂ E → JoinStrategy G k E := by
      intro E he
      have := Finset.card_lt_card he
      exact ih _ (by omega) E rfl
    have ext : AfterGrowth G k D S := fun E he => outer E he.le
    have fresh (A : Finset V) (hA : A ∈ J.parts) (a : V) (ha : a ∈ A)
        (high : Large G k D A) : Entry G k D A a := by
      obtain ⟨x,hx,_,win⟩ := fresh_entry below later (kids A hA) high
        (growth_exit J kids hb ext later hA) a ha
      exact ⟨x,hx,win⟩
    by_cases high : Large G k D H
    · exact fresh H hH w hw high
    obtain ⟨r,hr,safe,exits⟩ := union_escape (kids _ hH) (hb.1 _ hH) hw
    refine ⟨r,hr,.round safe ?_⟩
    intro z step1 step2
    have hzH := exits z step1 step2
    by_cases old : r ∈ D
    · rw [Finset.insert_eq_of_mem old]
      by_cases hzS : z ∈ S
      · obtain ⟨A,hA,hzA⟩ := J.covers _ hzS
        have hn : H ≠ A := fun he => hzH (he ▸ hzA)
        have hrA : r ∉ A := fun hrA => hn (J.sep hH hA hr hrA)
        exact reply_from_part hA (J.sub _ hH hr) hrA
          (fresh A hA z hzA (large_of_other_small hb hH hA hn high))
      · exact outer _ (Subset.rfl) r (J.sub _ hH hr) z hzS step2
    · exact growth_exit J kids hb ext later hH _ (Finset.ssubset_insert old) r hr z hzH step2

variable [Fintype V]

/-- The two possible zombie locations give an explicit confinement strategy. -/
private theorem confine {S A B : Finset V} (J : Split G true S) (allV : S = univ)
    (hA : A ∈ J.parts) (hB : B ∈ J.parts) (hne : A ≠ B)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) {D z r} (win : Forces G k D z r) :
    D ⊆ StrictNon G A a ∪ StrictNon G B b → (z = a ∨ z = b) →
    k ≤ (StrictNon G A a ∪ StrictNon G B b).card := by
  have edge := (J.cross _ hA _ hB hne a ha b hb).mpr rfl
  induction win with
  | scored h => exact fun sub _ => h.trans (Finset.card_le_card sub)
  | @step D z r safe choose next ih =>
    intro sub hz
    have hrS : r ∈ S := allV ▸ Finset.mem_univ r
    rcases hz with hz | hz
    · subst z
      have hr : r ∈ StrictNon G A a := J.non_join hA ha ▸ mem_strictNon.mpr ⟨hrS,safe⟩
      have hrA := (mem_strictNon.mp hr).1
      have br := ((J.cross _ hA _ hB hne _ hrA _ hb).mpr rfl).symm
      exact ih b edge br (Finset.insert_subset (Finset.mem_union_left _ hr) sub)
        (Or.inr rfl)
    · subst z
      have hr : r ∈ StrictNon G B b := J.non_join hB hb ▸ mem_strictNon.mpr ⟨hrS,safe⟩
      have hrB := (mem_strictNon.mp hr).1
      have ar := (J.cross _ hA _ hB hne _ ha _ hrB).mpr rfl
      exact ih a edge.symm ar (Finset.insert_subset (Finset.mem_union_right _ hr) sub)
        (Or.inl rfl)

omit [Fintype V] [DecidableEq V] in
/-- On the whole graph the top disjoint-union pieces cannot communicate. -/
private theorem stays {G : SimpleGraph V} {A : Finset V}
    (cl : ∀ a ∈ A, ∀ w, G.Adj a w → w ∈ A) {u v : V} (hu : u ∈ A)
    (path : G.Reachable u v) : v ∈ A := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact hu
  | tail _ step ih => exact cl _ ih _ step

omit [Fintype V] in
/-- The complement of a union has a walk of length at most two between any
two vertices of the union. -/
private theorem union_coreachable {H : Finset V} (tree : Cotree G false H)
    {u v : V} (hu : u ∈ H) (hv : v ∈ H) : Gᶜ.Reachable u v := by
  cases tree with
  | empty => simp at hu
  | leaf _ a =>
    simp only [Finset.mem_singleton] at hu hv
    rw [hu,hv]
  | node P kids =>
    obtain ⟨A,hA,huA⟩ := P.covers _ hu
    have across {C : Finset V} (hC : C ∈ P.parts) {a b : V}
        (ha : a ∈ C) (hb : b ∈ H) (hout : b ∉ C) : Gᶜ.Adj a b := by
      refine ⟨fun e => hout (e ▸ ha),fun adj => ?_⟩
      exact Bool.noConfusion ((P.cross_out hC ha hb hout).mp adj)
    by_cases hvA : v ∈ A
    · obtain ⟨B,hB,hn⟩ := P.other hA
      obtain ⟨w,hw⟩ := P.nonempty _ hB
      have hwA : w ∉ A := fun h => hn (P.sep hB hA hw h)
      have hwH := P.sub _ hB hw
      exact (across hA huA hwH hwA).reachable.trans (across hA hvA hwH hwA).reachable.symm
    · exact (across hA huA hv hvA).reachable

noncomputable def coComponent (G : SimpleGraph V) (v : V) : Finset V := by
  classical exact univ.filter (Gᶜ.Reachable v)

noncomputable def coComponents (G : SimpleGraph V) : Finset (Finset V) :=
  univ.image (coComponent G)

theorem root_parts_eq_coComponents (J : Split G true univ)
    (kids : ∀ H ∈ J.parts, Cotree G false H) : J.parts = coComponents G := by
  classical
  have component {H : Finset V} (hH : H ∈ J.parts) {v : V} (hv : v ∈ H) :
      coComponent G v = H := by
    ext w
    simp only [coComponent,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨fun path => stays (G := Gᶜ) ?_ hv path, fun hw => union_coreachable (kids _ hH) hv hw⟩
    intro a ha w adj
    by_contra hn
    exact adj.2 ((J.cross_out hH ha (Finset.mem_univ w) hn).mpr rfl)
  ext H
  simp only [coComponents,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · intro hH
    obtain ⟨v,hv⟩ := J.nonempty _ hH
    exact ⟨v,component hH hv⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨A,hA,hv⟩ := J.covers _ (Finset.mem_univ v)
    rwa [component hA hv]

/-- The least sum of deficits of *distinct* complement components. -/
noncomputable def coComponentBound (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ A ∈ coComponents G, ∃ B ∈ coComponents G,
    A ≠ B ∧ n = deficit G A + deficit G B}

/-- Reachability in the original game: the zombie must step one edge closer
and chooses adversarially among all such edges. Capture preempts scoring.
A surviving turn scores its departure vertex, including on a pass. -/
inductive GeodesicForces (G : SimpleGraph V) (k : ℕ) : Finset V → V → V → Prop
  | scored {D z r} (h : k ≤ D.card) : GeodesicForces G k D z r
  | step {D z r} (apart : z ≠ r)
      (survives : ∀ w, G.Adj z w → G.dist w r + 1 = G.dist z r → w ≠ r)
      (choose : ∀ w, G.Adj z w → G.dist w r + 1 = G.dist z r →
        { x // x ≠ w ∧ SurvivorMove G r x })
      (next : ∀ w h₁ h₂, GeodesicForces G k (insert r D) w (choose w h₁ h₂).val) :
      GeodesicForces G k D z r

omit [Fintype V] in
private theorem geodesicRound {D : Finset V} {z r : V} (apart : z ≠ r)
    (replies : ∀ w, G.Adj z w → G.dist w r + 1 = G.dist z r →
      w ≠ r ∧ ∃ x, x ≠ w ∧ SurvivorMove G r x ∧ GeodesicForces G k (insert r D) w x) :
    GeodesicForces G k D z r := by
  classical
  exact .step apart (fun w e h => (replies w e h).1)
    (fun w e h => ⟨(replies w e h).2.choose,(replies w e h).2.choose_spec.1,
      (replies w e h).2.choose_spec.2.1⟩) (fun w e h => (replies w e h).2.choose_spec.2.2)

def CanForceDamage (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ z, ∃ r, r ≠ z ∧ GeodesicForces G k ∅ z r

private theorem safe_distance (J : Split G true univ) {z r : V} (safe : Safe G z r) :
    G.dist z r = 2 := by
  obtain ⟨A,hA,hz⟩ := J.covers _ (Finset.mem_univ z)
  have hr : r ∈ A := by
    by_contra hn
    exact safe.2 ((J.cross_out hA hz (Finset.mem_univ r) hn).mpr rfl)
  obtain ⟨B,hB,ne⟩ := J.other hA
  obtain ⟨w,hw⟩ := J.nonempty _ hB
  have h2 : G.edist z r = 2 := SimpleGraph.edist_eq_two_iff.mpr
    ⟨safe.1,safe.2,w,(G.mem_commonNeighbors).mpr
      ⟨(J.cross _ hA _ hB ne.symm _ hz _ hw).mpr rfl,(J.cross _ hA _ hB ne.symm _ hr _ hw).mpr rfl⟩⟩
  simp [SimpleGraph.dist,h2]

omit [Fintype V] in
private theorem forces_at_same {D : Finset V} {w : V} (h : Forces G k D w w) :
    k ≤ D.card := by
  cases h with
  | scored h => exact h
  | step safe _ _ => exact (safe.1 rfl).elim

theorem forces_iff_geodesic (J : Split G true univ) {D : Finset V} {z r : V} :
    Forces G k D z r ↔ GeodesicForces G k D z r := by
  constructor
  · intro win
    induction win with
    | scored h => exact .scored h
    | @step D z r safe choose next ih =>
      refine geodesicRound safe.1 (fun w edge dist => ?_)
      have h2 := safe_distance J safe
      have hwr : G.Adj w r := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
      refine ⟨hwr.ne,?_⟩
      let x := (choose w edge hwr).val
      by_cases coll : x = w
      · have same : Forces G k (insert r D) w x := next w edge hwr
        rw [coll] at same
        exact ⟨r,hwr.ne.symm,Or.inl rfl,.scored (forces_at_same same)⟩
      · exact ⟨x,coll,(choose w edge hwr).property,ih w edge hwr⟩
  · intro win
    induction win with
    | scored h => exact .scored h
    | @step D z r apart survives choose next ih =>
      have safe : Safe G z r := by
        refine ⟨apart,fun adj => ?_⟩
        have dist := SimpleGraph.dist_eq_one_iff_adj.mpr adj
        exact survives r adj (by simp [dist]) rfl
      refine .round safe (fun w zw wr => ?_)
      have step : G.dist w r + 1 = G.dist z r := by
        rw [safe_distance J safe,SimpleGraph.dist_eq_one_iff_adj.mpr wr]
      exact ⟨_,(choose w zw step).property.2,ih w zw step⟩

private theorem starting_iff (J : Split G true univ) (noU : ∀ v, ¬ G.IsUniversal v) :
    CanForceDamage G k ↔ CanForce G k := by
  constructor
  · intro win z
    obtain ⟨r,_,h⟩ := win z
    exact ⟨r,(forces_iff_geodesic J).mpr h⟩
  · intro win z
    obtain ⟨r,h⟩ := win z
    by_cases eq : r = z
    · subst r
      have zero := forces_at_same h
      obtain ⟨w,hw⟩ : ∃ w : V, w ≠ z := by
        by_contra! all
        exact noU z (fun {w} hn => (hn (all w).symm).elim)
      exact ⟨w,hw,.scored zero⟩
    · exact ⟨r,eq,(forces_iff_geodesic J).mp h⟩

/-- The optimal damage is the supremum of the thresholds the survivor can force. -/
noncomputable def zombieDamage (G : SimpleGraph V) : ℕ := sSup {n : ℕ | CanForceDamage G n}

/-- The inductive cograph definition by finite joins and disjoint unions,
in reduced cotree form. -/
def IsCograph (G : SimpleGraph V) : Prop := ∃ b, Cotree G b univ

private theorem root_join (cg : IsCograph G) (conn : G.Connected)
    (noU : ∀ v, ¬ G.IsUniversal v) :
    ∃ J : Split G true univ, ∀ H ∈ J.parts, Cotree G false H := by
  obtain ⟨b,tree⟩ := cg
  generalize hs : (univ : Finset V) = S at tree
  cases tree with
  | empty =>
    obtain ⟨v⟩ := conn.nonempty
    have hv : v ∈ (∅ : Finset V) := hs ▸ Finset.mem_univ v
    exact (Finset.notMem_empty _ hv).elim
  | leaf b v =>
    exfalso
    apply noU v
    intro w hn
    have hw : w ∈ ({v} : Finset V) := hs ▸ Finset.mem_univ w
    exact (hn (Finset.mem_singleton.mp hw).symm).elim
  | @node b S P kids =>
    subst S
    cases b with
    | true => exact ⟨P,kids⟩
    | false =>
      obtain ⟨A,hA⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt P.many)
      obtain ⟨B,hB,ne⟩ := P.other hA
      obtain ⟨v,hv⟩ := P.nonempty _ hA
      obtain ⟨w,hw⟩ := P.nonempty _ hB
      have hwA : w ∈ A := by
        apply stays _ hv (conn v w)
        intro a ha y adj
        by_contra hn
        exact Bool.noConfusion ((P.cross_out hA ha (Finset.mem_univ y) hn).mp adj)
      exact (ne (P.sep hB hA hw hwA)).elim

private theorem root_bound_iff (J : Split G true univ)
    (kids : ∀ H ∈ J.parts, Cotree G false H) (noU : ∀ v, ¬ G.IsUniversal v) (k : ℕ) :
    CanForce G k ↔ k ≤ coComponentBound G := by
  classical
  let sums : Set ℕ := {n | ∃ A ∈ coComponents G, ∃ B ∈ coComponents G,
    A ≠ B ∧ n = deficit G A + deficit G B}
  change CanForce G k ↔ k ≤ sInf sums
  have co := root_parts_eq_coComponents J kids
  obtain ⟨A,hA⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt J.many)
  obtain ⟨B,hB,hne⟩ := J.other hA
  have non : sums.Nonempty := ⟨_,A,co ▸ hA,B,co ▸ hB,hne.symm,rfl⟩
  constructor
  · intro win
    obtain ⟨A,hA,B,hB,ne,eq⟩ := Nat.sInf_mem non
    rw [← co] at hA hB
    obtain ⟨a,ha,qa⟩ := deficit_attained G (J.nonempty _ hA)
    obtain ⟨b,hb,qb⟩ := deficit_attained G (J.nonempty _ hB)
    obtain ⟨r,hr⟩ := win a
    have hc := confine J rfl hA hB ne ha hb hr (Finset.empty_subset _) (Or.inl rfl)
    have := Finset.card_union_le (StrictNon G A a) (StrictNon G B b)
    omega
  · intro bound
    have bud : Budget J k ∅ := by
      constructor
      · intro H hH
        obtain ⟨v,hv,eq⟩ := deficit_attained G (J.nonempty _ hH)
        rw [← eq,← J.non_join hH hv,Finset.card_pos]
        by_contra! emp
        apply noU v
        intro w hn
        by_contra nonadj
        have hw : w ∈ StrictNon G univ v := mem_strictNon.mpr ⟨mem_univ _,hn,nonadj⟩
        simp [emp] at hw
      · intro H hH A hA hn
        have hh : deficit G H + deficit G A ∈ sums := ⟨H,co ▸ hH,A,co ▸ hA,hn,rfl⟩
        simpa using bound.trans (Nat.sInf_le hh)
    intro w
    obtain ⟨H,hH,hw⟩ := J.covers _ (Finset.mem_univ w)
    obtain ⟨x,_,win⟩ := all_join_strategies G k ∅ _ J kids bud
      (fun _ _ _ _ y hy => (hy (Finset.mem_univ y)).elim) H hH w hw
    exact ⟨x,win⟩

/-- Threshold form of Conjecture 20, including the opening minimizer's choice. -/
theorem canForce_iff_le (cg : IsCograph G) (conn : G.Connected)
    (noU : ∀ v, ¬ G.IsUniversal v) (k : ℕ) : CanForceDamage G k ↔ k ≤ coComponentBound G := by
  obtain ⟨J,kids⟩ := root_join cg conn noU
  exact (starting_iff J noU).trans (root_bound_iff J kids noU k)

/-- Davila's Conjecture 20 for every finite connected cograph without a universal vertex. -/
theorem davila_conjecture_20 (cg : IsCograph G) (conn : G.Connected)
    (noU : ∀ v, ¬ G.IsUniversal v) : zombieDamage G = coComponentBound G := by
  have eq : {n : ℕ | CanForceDamage G n} = Set.Iic (coComponentBound G) :=
    Set.ext fun n => canForce_iff_le cg conn noU n
  simp [zombieDamage,eq]

section Seinsche

variable {W : Type*}

/-- The three edges and three missing edges of a four-vertex induced path. -/
def InducedP4 (G : SimpleGraph W) (a b c d : W) : Prop :=
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d

/-- The six edge conditions of an induced path force four distinct vertices. -/
theorem InducedP4.distinct {G : SimpleGraph W} {a b c d : W} (h : InducedP4 G a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨ab,bc,cd,ac,ad,bd⟩ := h
  exact ⟨ab.ne, fun e => ad (e ▸ cd), fun e => bd (e ▸ ab.symm), bc.ne,
    fun e => ad (e ▸ ab), cd.ne⟩

/-- A graph with no induced path on four vertices. -/
def P4Free (G : SimpleGraph W) : Prop := ∀ a b c d, ¬ InducedP4 G a b c d

/-- The six edge tests exclude exactly the induced embeddings of mathlib's
four-vertex path graph. -/
theorem p4Free_iff_no_pathGraph_embedding (G : SimpleGraph W) :
    P4Free G ↔ ¬ Nonempty (SimpleGraph.pathGraph 4 ↪g G) := by
  constructor
  · rintro free ⟨e⟩
    apply free (e 0) (e 1) (e 2) (e 3)
    simp [InducedP4, SimpleGraph.pathGraph_adj]
  · intro noPath a b c d path
    apply noPath
    let vertex : Fin 4 → W
      | 0 => a
      | 1 => b
      | 2 => c
      | 3 => d
    have cases4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    obtain ⟨nab,nac,nad,nbc,nbd,ncd⟩ := path.distinct
    obtain ⟨ab,bc,cd,ac,ad,bd⟩ := path
    refine ⟨{ toFun := vertex, inj' := ?_, map_rel_iff' := ?_ }⟩
    · intro i j
      rcases cases4 i with rfl | rfl | rfl | rfl <;>
        rcases cases4 j with rfl | rfl | rfl | rfl <;>
        simp [vertex, nab, nac, nad, nbc, nbd, ncd, ne_comm]
    · intro i j
      change G.Adj (vertex i) (vertex j) ↔ (SimpleGraph.pathGraph 4).Adj i j
      rcases cases4 i with rfl | rfl | rfl | rfl <;>
        rcases cases4 j with rfl | rfl | rfl | rfl <;>
        simp [vertex, SimpleGraph.pathGraph_adj, ab, bc, cd, ac, ad, bd,
          SimpleGraph.adj_comm]

private theorem two_steps_of_p4Free {G : SimpleGraph W} (free : P4Free G)
    {x y : W} (reach : G.Reachable x y) :
    x = y ∨ G.Adj x y ∨ ∃ v, G.Adj x v ∧ G.Adj v y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at reach
  induction reach with
  | refl => exact Or.inl rfl
  | @tail y z _ yz ih =>
    rcases ih with rfl | xy | ⟨v,xv,vy⟩
    · exact Or.inr (Or.inl yz)
    · exact Or.inr (Or.inr ⟨y,xy,yz⟩)
    · by_cases xz : G.Adj x z
      · exact Or.inr (Or.inl xz)
      by_cases xy : G.Adj x y
      · exact Or.inr (Or.inr ⟨y,xy,yz⟩)
      by_cases vz : G.Adj v z
      · exact Or.inr (Or.inr ⟨v,xv,vz⟩)
      exact (free x v y z ⟨xv,vy,yz,xy,xz,vz⟩).elim

/-- In a finite induced-P4-free graph with at least two vertices, either the graph
or its complement fails to be preconnected (Seinsche's theorem). -/
theorem seinsche [Fintype W] (G : SimpleGraph W) (hG : P4Free G)
    (hsize : 1 < Fintype.card W) : ¬ G.Preconnected ∨ ¬ Gᶜ.Preconnected := by
  classical
  by_cases conn : G.Preconnected
  · right
    intro co
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hsize
    obtain ⟨x⟩ := (inferInstance : Nonempty W)
    let A (y : W) := Finset.univ.filter (fun v => G.Adj x v ∧ G.Adj y v)
    have memA (v y : W) : v ∈ A y ↔ G.Adj x v ∧ G.Adj y v := by simp [A]
    let S := Finset.univ.filter (fun y => ¬ G.Adj x y)
    have memS (y : W) : y ∈ S ↔ ¬ G.Adj x y := by simp [S]
    obtain ⟨y,hy,minimal⟩ := S.exists_min_image (fun y => (A y).card)
      ⟨x,(memS x).mpr (G.loopless.irrefl x)⟩
    have nxy := (memS y).mp hy
    -- Common neighborhoods of two nonneighbors of x are nested.
    have least (z : W) (hz : z ∈ S) : A y ⊆ A z := by
      by_contra hn
      obtain ⟨v,hv,hvz⟩ := Finset.not_subset.mp hn
      obtain ⟨xv,yv⟩ := (memA v y).mp hv
      have nzv : ¬ G.Adj z v := fun zv => hvz ((memA v z).mpr ⟨xv,zv⟩)
      have nzx := (memS z).mp hz
      have flip : ¬ A z ⊆ A y := fun sub =>
        hn (Finset.eq_of_subset_of_card_le sub (minimal z hz)).symm.subset
      obtain ⟨u,hu,huy⟩ := Finset.not_subset.mp flip
      obtain ⟨xu,zu⟩ := (memA u z).mp hu
      have nyu : ¬ G.Adj y u := fun yu => huy ((memA u y).mpr ⟨xu,yu⟩)
      have nyz : ¬ G.Adj y z := fun yz =>
        hG x v y z ⟨xv,yv.symm,yz,nxy,nzx,fun vz => nzv vz.symm⟩
      by_cases vu : G.Adj v u
      · exact hG y v u z ⟨yv,vu,zu.symm,nyu,nyz,fun vz => nzv vz.symm⟩
      · exact hG y v x u ⟨yv,xv.symm,xu,fun yx => nxy yx.symm,nyu,vu⟩
    have cross (v : W) (hv : v ∈ A y) (u : W) (hu : u ∉ A y) : G.Adj v u := by
      obtain ⟨xv,yv⟩ := (memA v y).mp hv
      by_cases xu : G.Adj x u
      · have nyu : ¬ G.Adj y u := fun yu => hu ((memA u y).mpr ⟨xu,yu⟩)
        exact by_contra fun vu =>
          hG y v x u ⟨yv,xv.symm,xu,fun yx => nxy yx.symm,nyu,vu⟩
      · exact ((memA v u).mp (least u ((memS u).mpr xu) hv)).2.symm
    have someA : (A y).Nonempty := by
      rcases two_steps_of_p4Free hG (conn x y) with rfl | xy | ⟨v,xv,vy⟩
      · obtain ⟨v,xv⟩ := conn.exists_adj_of_nontrivial x
        exact ⟨v,(memA v x).mpr ⟨xv,xv⟩⟩
      · exact (nxy xy).elim
      · exact ⟨v,(memA v y).mpr ⟨xv,vy.symm⟩⟩
    obtain ⟨v,hv⟩ := someA
    have closed (w : W) (path : Gᶜ.Reachable v w) : w ∈ A y := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at path
      induction path with
      | refl => exact hv
      | @tail u z _ edge ih =>
        exact by_contra fun hout => (G.compl_adj u z |>.mp edge).2 (cross u ih z hout)
    exact (G.loopless.irrefl x) ((memA x y).mp (closed x (co v x))).1
  · exact Or.inl conn

end Seinsche

private def separatingGraph (G : SimpleGraph V) : Bool → SimpleGraph V
  | false => G
  | true => Gᶜ

/-- A disconnected induced graph splits into its connected components. Using the
complement gives a complete join in the original graph. -/
private theorem component_split (G : SimpleGraph V) (b : Bool) (S : Finset V)
    (disconnected : ¬ ((separatingGraph G b).induce (S : Set V)).Preconnected) :
    ∃ P : Split G b S, ∀ H ∈ P.parts,
      ((separatingGraph G b).induce (H : Set V)).Preconnected := by
  classical
  let K := separatingGraph G b
  let D := K.induce (S : Set V)
  let _ := Fintype.ofFinite D.ConnectedComponent
  let part (C : D.ConnectedComponent) := C.supp.toFinset.map (Function.Embedding.subtype (· ∈ S))
  have memPart {C : D.ConnectedComponent} {v : V} :
      v ∈ part C ↔ ∃ hv : v ∈ S, D.connectedComponentMk ⟨v,hv⟩ = C := by
    simp only [part, mem_map, Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
    constructor
    · rintro ⟨⟨w,hw⟩,hc,rfl⟩
      exact ⟨hw,hc⟩
    · rintro ⟨hv,hc⟩
      exact ⟨⟨v,hv⟩,hc,rfl⟩
  have inject : Function.Injective part := by
    intro C E eq
    obtain ⟨v,hv⟩ := C.exists_rep
    have vm : (v : V) ∈ part C := memPart.mpr ⟨v.property,hv⟩
    obtain ⟨_,hw⟩ := memPart.mp (eq ▸ vm : (v : V) ∈ part E)
    exact hv.symm.trans hw
  let parts := univ.image part
  have memParts {H : Finset V} : H ∈ parts ↔ ∃ C, part C = H := by simp [parts]
  have distinct {C E : D.ConnectedComponent} (hCE : C ≠ E) {a d : V}
      (ha : a ∈ part C) (hd : d ∈ part E) : a ≠ d ∧ ¬ K.Adj a d := by
    obtain ⟨has,hac⟩ := memPart.mp ha
    obtain ⟨hds,hde⟩ := memPart.mp hd
    refine ⟨?_,?_⟩
    · rintro rfl
      exact hCE (hac.symm.trans hde)
    · intro edge
      have e : D.Adj ⟨a,has⟩ ⟨d,hds⟩ := edge
      exact hCE (hac.symm.trans ((SimpleGraph.ConnectedComponent.sound e.reachable).trans hde))
  refine ⟨{
    parts := parts
    many := ?_
    nonempty := ?_
    sub := ?_
    covers := ?_
    disjoint := ?_
    cross := ?_ }, ?_⟩
  · have : Nontrivial D.ConnectedComponent :=
      not_subsingleton_iff_nontrivial.mp fun h => disconnected (SimpleGraph.subsingleton_connectedComponent_iff.mp h)
    simpa [parts, Finset.card_image_of_injective _ inject] using
      (Fintype.one_lt_card : 1 < Fintype.card D.ConnectedComponent)
  · intro H hH
    obtain ⟨C,rfl⟩ := memParts.mp hH
    obtain ⟨v,hv⟩ := C.exists_rep
    exact ⟨v,memPart.mpr ⟨v.property,hv⟩⟩
  · intro H hH x hx
    obtain ⟨C,rfl⟩ := memParts.mp hH
    exact (memPart.mp hx).choose
  · intro v hv
    exact ⟨_,memParts.mpr ⟨_,rfl⟩,memPart.mpr ⟨hv,rfl⟩⟩
  · intro A hA B hB ne
    obtain ⟨C,rfl⟩ := memParts.mp hA
    obtain ⟨E,rfl⟩ := memParts.mp hB
    exact Finset.disjoint_left.mpr fun _ ha hb => (distinct (ne ∘ congrArg part) ha hb).1 rfl
  · intro A hA B hB ne a ha d hd
    obtain ⟨C,rfl⟩ := memParts.mp hA
    obtain ⟨E,rfl⟩ := memParts.mp hB
    have ⟨hn,he⟩ := distinct (ne ∘ congrArg part) ha hd
    cases b with
    | false => simp_all [K,separatingGraph]
    | true =>
      have adj : G.Adj a d := by_contra fun h => he ⟨hn,h⟩
      simp [adj]
  · intro H hH
    obtain ⟨C,rfl⟩ := memParts.mp hH
    let embed : C.toSimpleGraph →g K.induce (part C : Set V) := {
      toFun := fun x => ⟨x.val.val,memPart.mpr ⟨x.val.property,x.property⟩⟩
      map_rel' := fun h => h }
    intro x y
    obtain ⟨hxS,hxc⟩ := memPart.mp x.property
    obtain ⟨hyS,hyc⟩ := memPart.mp y.property
    exact (C.reachable_toSimpleGraph hxc hyc).map embed

omit [Fintype V] in
private theorem Split.card_lt {G : SimpleGraph V} {b : Bool} {S : Finset V}
    (P : Split G b S) {H : Finset V} (hH : H ∈ P.parts) : H.card < S.card := by
  obtain ⟨A,hA,ne⟩ := P.other hH
  obtain ⟨v,hv⟩ := P.nonempty A hA
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨P.sub _ hH, fun eq => ne (P.sep hA hH hv (eq ▸ P.sub _ hA hv))⟩)

/-- Restricting the vertex set preserves induced-P4-freeness. -/
theorem P4Free.induce {W : Type*} {K : SimpleGraph W} (free : P4Free K) (s : Set W) :
    P4Free (K.induce s) := fun a b c d => free a.val b.val c.val d.val

omit [DecidableEq V] [Fintype V] in
private theorem complement_induce (S : Finset V) :
    (G.induce (S : Set V))ᶜ = Gᶜ.induce (S : Set V) := by
  ext a b
  change (a ≠ b ∧ ¬ G.Adj a.val b.val) ↔ a.val ≠ b.val ∧ ¬ G.Adj a.val b.val
  exact and_congr_left fun _ => not_congr Subtype.ext_iff

/-- At a nonsingleton node, use the connected components of the graph or of
its complement. Each part is connected on the side just used, which forces the
opposite operation at its own root. -/
private theorem cotree_of_opposite_preconnected (free : P4Free G) (S : Finset V)
    (b : Bool) (connected : ((separatingGraph G (!b)).induce (S : Set V)).Preconnected) :
    Cotree G b S := by
  classical
  by_cases h0 : S = ∅
  · subst S
    exact .empty b
  by_cases h1 : S.card = 1
  · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp h1
    exact .leaf b v
  have size : 1 < Fintype.card S := by
    have pos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h0)
    rw [Fintype.card_coe]
    omega
  have dichotomy := seinsche (G.induce (S : Set V)) (free.induce _) size
  rw [complement_induce] at dichotomy
  have disconnected : ¬ ((separatingGraph G b).induce (S : Set V)).Preconnected := by
    cases b with
    | false => exact dichotomy.resolve_right (fun h => h connected)
    | true => exact dichotomy.resolve_left (fun h => h connected)
  obtain ⟨P,children⟩ := component_split G b S disconnected
  refine .node P fun H hH => cotree_of_opposite_preconnected free H (!b) ?_
  simpa using children H hH
termination_by S.card
decreasing_by
  classical exact P.card_lt hH

/-- Every finite graph without an induced four-vertex path has a reduced cotree,
including the empty graph. -/
theorem isCograph_of_p4Free (free : P4Free G) : IsCograph G := by
  classical
  let S : Finset V := univ
  rcases (G.induce (S : Set V)).connected_or_preconnected_compl with con | co
  · exact ⟨true,cotree_of_opposite_preconnected free S true con.preconnected⟩
  · rw [complement_induce] at co
    exact ⟨false,cotree_of_opposite_preconnected free S false co⟩

omit [DecidableEq V] [Fintype V] in
/-- An induced four-vertex path stays within a single child of any cotree node.
In a union its edges force this. In a join use the edges of its complement path. -/
private theorem Split.contains_inducedP4 {b : Bool} {S : Finset V} (P : Split G b S)
    {a v c d : V} (ha : a ∈ S) (hv : v ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (path : InducedP4 G a v c d) :
    ∃ H ∈ P.parts, a ∈ H ∧ v ∈ H ∧ c ∈ H ∧ d ∈ H := by
  obtain ⟨H,hH,haH⟩ := P.covers a ha
  obtain ⟨av,vc,cd,ac,ad,vd⟩ := path
  refine ⟨H,hH,haH,?_⟩
  cases b with
  | false =>
    have step {x y : V} (hx : x ∈ H) (hy : y ∈ S) (edge : G.Adj x y) : y ∈ H :=
      by_contra fun ho => Bool.noConfusion ((P.cross_out hH hx hy ho).mp edge)
    have hvH := step haH hv av
    have hcH := step hvH hc vc
    exact ⟨hvH,hcH,step hcH hd cd⟩
  | true =>
    have step {x y : V} (hx : x ∈ H) (hy : y ∈ S) (miss : ¬ G.Adj x y) : y ∈ H :=
      by_contra fun ho => miss ((P.cross_out hH hx hy ho).mpr rfl)
    have hdH := step haH hd ad
    exact ⟨step hdH hv (fun e => vd e.symm),step haH hc ac,hdH⟩

omit [DecidableEq V] [Fintype V] in
/-- Every induced subgraph represented by a reduced cotree is P4-free. -/
theorem Cotree.p4Free_induce {b : Bool} {S : Finset V} (tree : Cotree G b S) :
    P4Free (G.induce (S : Set V)) := by
  induction tree with
  | empty => intro a; exact (Finset.notMem_empty _ a.property).elim
  | leaf b v =>
    intro a e c d path
    exact path.1.ne (Subtype.ext ((mem_singleton.mp a.property).trans (mem_singleton.mp e.property).symm))
  | node P _ ih =>
    intro a e c d path
    obtain ⟨H,hH,ha,he,hc,hd⟩ :=
      P.contains_inducedP4 a.property e.property c.property d.property path
    exact ih H hH ⟨a.val,ha⟩ ⟨e.val,he⟩ ⟨c.val,hc⟩ ⟨d.val,hd⟩ path

/-- The forbidden induced subgraph and reduced cotree characterizations agree
for every finite simple graph. -/
theorem p4Free_iff_isCograph : P4Free G ↔ IsCograph G := by
  refine ⟨isCograph_of_p4Free,?_⟩
  rintro ⟨b,tree⟩ a v c d path
  exact tree.p4Free_induce ⟨a,mem_univ _⟩ ⟨v,mem_univ _⟩ ⟨c,mem_univ _⟩ ⟨d,mem_univ _⟩ path

/-- A connected nontrivial P4-free graph is the complete join of its actual
complement components. Each of these at least two parts has a union cotree or
is a leaf. -/
theorem p4Free_join_coComponents (free : P4Free G) (conn : G.Connected)
    (size : 1 < Fintype.card V) :
    ∃ J : Split G true univ, J.parts = coComponents G ∧ 1 < J.parts.card ∧
      ∀ H ∈ J.parts, Cotree G false H := by
  classical
  have disconnected : ¬ (Gᶜ.induce ((univ : Finset V) : Set V)).Preconnected := by
    rw [Finset.coe_univ, (SimpleGraph.induceUnivIso Gᶜ).preconnected_iff]
    exact (seinsche G free size).resolve_left (fun h => h conn.preconnected)
  obtain ⟨J,connected⟩ := component_split G true univ disconnected
  have kids (H) (hH : H ∈ J.parts) : Cotree G false H :=
    cotree_of_opposite_preconnected free H false (connected H hH)
  exact ⟨J,root_parts_eq_coComponents J kids,J.many,kids⟩

/-- Conjecture 20 in the forbidden-induced-path formulation. The bound takes the
minimum sum over distinct connected components of the actual complement graph. -/
theorem davila_conjecture_20_p4Free (free : P4Free G) (conn : G.Connected)
    (noU : ∀ v, ¬ G.IsUniversal v) : zombieDamage G = coComponentBound G :=
  davila_conjecture_20 (isCograph_of_p4Free free) conn noU

/-- There are distinct co-components attaining the smallest and second-smallest
deficits, counted with multiplicity, and their sum is the optimal damage. -/
theorem zombieDamage_eq_two_smallest (free : P4Free G) (conn : G.Connected)
    (noU : ∀ v, ¬ G.IsUniversal v) :
    ∃ A ∈ coComponents G, ∃ B ∈ coComponents G, A ≠ B ∧
      (∀ H ∈ coComponents G, deficit G A ≤ deficit G H) ∧
      (∀ H ∈ coComponents G, H ≠ A → deficit G B ≤ deficit G H) ∧
      zombieDamage G = deficit G A + deficit G B := by
  classical
  obtain ⟨J,kids⟩ := root_join (isCograph_of_p4Free free) conn noU
  have co := root_parts_eq_coComponents J kids
  have non := Finset.card_pos.mp (Nat.zero_lt_of_lt J.many)
  obtain ⟨A,hA,first⟩ := J.parts.exists_min_image (deficit G) non
  obtain ⟨C,hC,hCA⟩ := J.other hA
  obtain ⟨B,hB,second⟩ := (J.parts.erase A).exists_min_image (deficit G)
    ⟨C,mem_erase.mpr ⟨hCA,hC⟩⟩
  obtain ⟨hne,hB⟩ := mem_erase.mp hB
  have next (H) (hH : H ∈ J.parts) (hne : H ≠ A) :=
    second H (mem_erase.mpr ⟨hne,hH⟩)
  refine ⟨A,co ▸ hA,B,co ▸ hB,hne.symm,co ▸ first,co ▸ next,?_⟩
  rw [davila_conjecture_20_p4Free free conn noU]
  let sums : Set ℕ := {n | ∃ X ∈ J.parts, ∃ Y ∈ J.parts, X ≠ Y ∧ n = deficit G X + deficit G Y}
  have mem : deficit G A + deficit G B ∈ sums := ⟨A,hA,B,hB,hne.symm,rfl⟩
  unfold coComponentBound
  rw [← co]
  change sInf sums = _
  refine le_antisymm (Nat.sInf_le mem) ?_
  obtain ⟨X,hX,Y,hY,ne,eq⟩ := Nat.sInf_mem ⟨_,mem⟩
  rw [eq]
  by_cases e : Y = A
  · subst Y
    simpa [Nat.add_comm] using Nat.add_le_add_right (next X hX ne) (deficit G A)
  · exact Nat.add_le_add (first X hX) (next Y hY e)

#print axioms p4Free_iff_no_pathGraph_embedding
#print axioms InducedP4.distinct
#print axioms seinsche
#print axioms P4Free.induce
#print axioms isCograph_of_p4Free
#print axioms Cotree.p4Free_induce
#print axioms p4Free_iff_isCograph
#print axioms p4Free_join_coComponents
#print axioms davila_conjecture_20_p4Free
#print axioms zombieDamage_eq_two_smallest

#print axioms deficit_eq_order_sub_maxDegree
#print axioms forces_iff_geodesic
#print axioms root_parts_eq_coComponents
#print axioms canForce_iff_le
#print axioms davila_conjecture_20

end DavilaCographZombie

-- Path burning
namespace PathBurning

/-- Vertices of the path are the integers from zero through n - 1. -/
def Near (x y r : ℕ) : Prop := x ≤ y + r ∧ y ≤ x + r

theorem near_one_iff_path {n : ℕ} (x y : Fin n) :
    Near x.val y.val 1 ↔ x = y ∨ (SimpleGraph.pathGraph n).Adj x y := by
  rw [SimpleGraph.pathGraph_adj, Fin.ext_iff]
  unfold Near
  omega

#print axioms near_one_iff_path

def ball (n x r : ℕ) : Finset ℕ :=
  Finset.Ico (x - r) (min n (x + r + 1))

private theorem mem_ball {n x y r : ℕ} :
    y ∈ ball n x r ↔ y < n ∧ Near x y r := by
  simp only [ball, Finset.mem_Ico, lt_min_iff, Near]
  omega

/-- F r records the fire after r more spreads in the absence of new sources. -/
abbrev Fire := ℕ → Finset ℕ

def ignite (n : ℕ) (F : Fire) (x : ℕ) : Fire :=
  fun r => F (r + 1) ∪ ball n x r

/-- After the last vertex burns, the play may be padded by arbitrary selections. -/
def Legal (n : ℕ) (F : Fire) (x : ℕ) : Prop :=
  x < n ∧ (x ∉ F 1 ∨ ∀ y < n, y ∈ F 1)

/-- Deadline minimax. The active player chooses after the simultaneous spread. -/
def Wins (n : ℕ) : ℕ → Bool → Fire → Prop
  | 0, _, F => ∀ y < n, y ∈ F 0
  | r + 1, true, F => ∃ x, Legal n F x ∧ Wins n r false (ignite n F x)
  | r + 1, false, F => ∀ x, Legal n F x → Wins n r true (ignite n F x)

def burnerWins (n rounds : ℕ) := Wins n rounds true (fun _ => ∅)

/-- Taking one further time step is exactly the closed path neighborhood. -/
def Coherent (n : ℕ) (F : Fire) : Prop :=
  ∀ r y, y ∈ F (r+1) ↔ y < n ∧ ∃ z ∈ F r, Near z y 1

theorem coherent_empty (n : ℕ) : Coherent n (fun _ => ∅) := by simp [Coherent]

private theorem ball_step {n c r y : ℕ} (hc : c < n) :
    y ∈ ball n c (r+1) ↔ y < n ∧ ∃ z ∈ ball n c r, Near z y 1 := by
  simp only [mem_ball, Near]
  constructor
  · rintro ⟨hy,h₁,h₂⟩
    refine ⟨hy,?_⟩
    by_cases h : c ≤ y
    · exact ⟨max c (y-1),by omega,by omega⟩
    · exact ⟨min c (y+1),by omega,by omega⟩
  · rintro ⟨hy,z,⟨_,h₁,h₂⟩,h₃,h₄⟩
    exact ⟨hy,by omega,by omega⟩

theorem coherent_ignite {n c : ℕ} {F : Fire} (hF : Coherent n F) (hc : c < n) :
    Coherent n (ignite n F c) := by
  intro r y
  simp only [ignite, Finset.mem_union]
  rw [hF (r+1) y, ball_step hc]
  constructor
  · rintro (⟨hy,z,hz,hd⟩ | ⟨hy,z,hz,hd⟩)
    · exact ⟨hy,z,Or.inl hz,hd⟩
    · exact ⟨hy,z,Or.inr hz,hd⟩
  · rintro ⟨hy,z,hz | hz,hd⟩
    · exact Or.inl ⟨hy,z,hz,hd⟩
    · exact Or.inr ⟨hy,z,hz,hd⟩

theorem ignite_current {n c : ℕ} (F : Fire) (hc : c < n) :
    ignite n F c 0 = insert c (F 1) := by
  ext y
  by_cases he : y = c
  · subst y
    simp [ignite, mem_ball, Near, hc]
  · have far : ¬ Near c y 0 := by unfold Near; omega
    simp [ignite, mem_ball, far, he]

#print axioms coherent_empty
#print axioms coherent_ignite
#print axioms ignite_current

private def Spreads (n : ℕ) (F : Fire) : Prop :=
  ∀ d r x y, x ∈ F d → y < n → Near x y r → y ∈ F (d + r)

private theorem spreads_empty (n : ℕ) : Spreads n (fun _ => ∅) := by simp [Spreads]

private theorem spreads_ignite {n : ℕ} {F : Fire} (hF : Spreads n F) (c : ℕ) :
    Spreads n (ignite n F c) := by
  intro d r x y hx hy hxy
  simp only [ignite, Finset.mem_union, mem_ball] at hx ⊢
  obtain h | ⟨_,hc⟩ := hx
  · simpa [Nat.add_right_comm] using Or.inl (b := y < n ∧ Near c y (d+r))
      (hF (d+1) r x y h hy hxy)
  · right
    refine ⟨hy, ?_⟩
    unfold Near at *
    omega

private theorem play_target {n c : ℕ} {F : Fire} (hF : Spreads n F) (hc : c < n) :
    ∃ x, Legal n F x ∧ ∀ r y, y < n → Near c y r → y ∈ ignite n F x r := by
  classical
  by_cases h : c ∈ F 1
  · by_cases hall : ∀ x < n, x ∈ F 1
    · exact ⟨c, ⟨hc, Or.inr hall⟩, fun _ _ hy hd =>
        Finset.mem_union_right _ (mem_ball.mpr ⟨hy, hd⟩)⟩
    · push Not at hall
      obtain ⟨x,hx,hout⟩ := hall
      refine ⟨x, ⟨hx, Or.inl hout⟩, fun r y hy hcy => Finset.mem_union_left _ ?_⟩
      simpa [Nat.add_comm] using hF 1 r c y h hy hcy
  · exact ⟨c, ⟨hc, Or.inl h⟩, fun _ _ hy hd =>
      Finset.mem_union_right _ (mem_ball.mpr ⟨hy, hd⟩)⟩

private theorem final_selection {n missing : ℕ} {F : Fire}
    (h : ∀ y < n, y ≠ missing → y ∈ F 1) : Wins n 1 false F := by
  intro x hx y hy
  by_cases hb : y ∈ F 1
  · exact Finset.mem_union_left _ hb
  · have heq : y = missing := by by_contra hn; exact hb (h y hy hn)
    obtain ⟨hxn,hl | hall⟩ := hx
    · have hxm : x = missing := by by_contra hn; exact hl (h x hxn hn)
      exact Finset.mem_union_right _ (mem_ball.mpr ⟨hy, by simp [Near, hxm, heq]⟩)
    · exact (hb (hall y hy)).elim

/-- A schedule for the remaining pairs of rounds may leave one vertex for
the mandatory last selection. The largest-radius target is played first. -/
private theorem schedule {n : ℕ} (k : ℕ) (F : Fire) (hF : Spreads n F)
    (c : ℕ → ℕ) (missing : ℕ) (hc : ∀ j < k+1, c j < n)
    (cover : ∀ y < n, y ≠ missing → y ∈ F (2*(k+1)) ∨
      ∃ j < k+1, Near (c j) y (2*j+1)) : Wins n (2*(k+1)) true F := by
  induction k generalizing F with
  | zero =>
    obtain ⟨x,hx,hball⟩ := play_target hF (hc 0 (by omega))
    refine ⟨x,hx,final_selection (missing := missing) ?_⟩
    intro y hy hm
    obtain hold | ⟨j,hj,hd⟩ := cover y hy hm
    · exact Finset.mem_union_left _ hold
    · have : j = 0 := by omega
      subst j
      exact hball 1 y hy hd
  | succ k ih =>
    obtain ⟨x,hx,hball⟩ := play_target hF (hc (k+1) (by omega))
    rw [show 2*(k+1+1) = (2*(k+1)+1)+1 by omega]
    refine ⟨x,hx,?_⟩
    intro z _
    apply ih (ignite n (ignite n F x) z) (spreads_ignite (spreads_ignite hF x) z)
      (fun j hj => hc j (by omega))
    intro y hy hm
    obtain hold | ⟨j,hj,hd⟩ := cover y hy hm
    · left
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact hold
    · by_cases he : j = k+1
      · subst j
        left
        exact Finset.mem_union_left _ (hball _ y hy hd)
      · exact Or.inr ⟨j,by omega,hd⟩

/-- Total length of the first k blocks of lengths 3, 7, 11, ... . -/
private def total : ℕ → ℕ
  | 0 => 0
  | k+1 => total k + (4*k+3)

private theorem total_eq (k : ℕ) : total k = k*(2*k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [total,ih]; ring

/-- A gap after the first p blocks shifts all subsequent blocks by one vertex. -/
private def center (a p j : ℕ) := a + total j + (if p ≤ j then 1 else 0) + 2*j+1

private theorem tile {p k a y : ℕ} (hp : p ≤ k)
    (lo : a ≤ y) (hi : y ≤ a + total k) (hne : y ≠ a + total p) :
    ∃ j < k, Near (center a p j) y (2*j+1) := by
  induction k generalizing p with
  | zero =>
    have he : p = 0 := by omega
    subst p
    simp only [total,Nat.add_zero] at hi hne
    omega
  | succ k ih =>
    by_cases hpk : p ≤ k
    · by_cases hb : y ≤ a + total k
      · obtain ⟨j,hj,hd⟩ := ih hpk hb hne
        exact ⟨j,by omega,hd⟩
      · refine ⟨k,by omega,?_⟩
        simp only [center, ite_eq_left hpk, Near, total] at *
        omega
    · have hp' : p = k+1 := by omega
      subst p
      by_cases hb : y < a + total k
      · -- With no gap in the prefix, put its gap at the right boundary.
        obtain ⟨j,hj,hd⟩ := ih (p := k) (by omega) (by omega) (by omega)
        refine ⟨j,by omega,?_⟩
        simpa [center,show ¬ k+1 ≤ j by omega, show ¬ k ≤ j by omega] using hd
      · refine ⟨k,by omega,?_⟩
        simp only [center, ite_eq_right (show ¬ k+1 ≤ k by omega), Near, total] at *
        omega

private theorem close_gap {R x a : ℕ} (k : ℕ) (left : a ≤ x+R)
    (right : x ≤ a+total k+R) (width : 2*k ≤ R) :
    ∃ p ≤ k, Near x (a+total p) R := by
  induction k with
  | zero => exact ⟨0,by omega,by simpa [Near,total] using And.intro right left⟩
  | succ k ih =>
    by_cases h : x ≤ a+total k+R
    · obtain ⟨p,hp,hd⟩ := ih h (by omega)
      exact ⟨p,by omega,hd⟩
    · exact ⟨k+1,by omega, by dsimp [Near]; rw [total] at right ⊢; omega⟩

private theorem total_mono : Monotone total :=
  monotone_nat_of_le_succ (fun j => by rw [total]; omega)

def order (t : ℕ) := t*(t+1)/2 + 2

private theorem order_decomp (k : ℕ) :
    order (2*(k+1)+2) = 2*(2*(k+1)+2) + total (k+1) + 1 := by
  rw [total_eq, order,
    show (2*(k+1)+2)*(2*(k+1)+2+1) = 2*((k+2)*(2*k+5)) by ring,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  ring

private theorem family_strategy (k : ℕ) :
    burnerWins (order (2*(k+1)+2)) (2*(k+1)+2) := by
  classical
  let t := 2*(k+1)+2
  let n := order t
  let a := 2*t
  have hn : n = a+total (k+1)+1 := order_decomp k
  have ht : t = 2*(k+1)+2 := rfl
  have ha : a = 2*t := rfl
  have htn : t < n := by omega
  let opening := ignite n (fun _ => ∅) t
  refine ⟨t,⟨htn, Or.inl (by simp)⟩,?_⟩
  intro x hx
  change Legal n opening x at hx
  have hopen (r y : ℕ) : y ∈ opening r ↔ y < n ∧ Near t y r := by
    simp [opening,ignite,mem_ball]
  have hlegal : ¬ Near t x 1 := by
    intro h
    rcases hx.2 with hno | hall
    · exact hno ((hopen 1 x).mpr ⟨hx.1,h⟩)
    · obtain ⟨_,hab,_⟩ := (hopen 1 0).mp (hall 0 (by omega))
      omega
  have hchoice : ∃ p ≤ k+1, Near x 0 (2*(k+1)) ∨ Near x (a+total p) (2*(k+1)) := by
    by_cases hleft : x ≤ 2*(k+1)
    · exact ⟨0,by omega, Or.inl (by simp [Near,hleft])⟩
    · have hlarge : t+2 ≤ x := by unfold Near at hlegal; omega
      obtain ⟨p,hp,hgap⟩ := close_gap (R := 2*(k+1)) (x := x) (a := a) (k+1)
        (by omega) (by have := hx.1; omega) (by omega)
      exact ⟨p,hp,Or.inr hgap⟩
  obtain ⟨p,hp,hchoice⟩ := hchoice
  let gap := a+total p
  let F := ignite n opening x
  have hc (j : ℕ) (hj : j < k+1) : center a p j < n := by
    have hh := total_mono (show j+1 ≤ k+1 by omega)
    rw [total] at hh
    simp only [center]
    split <;> omega
  have middle (y : ℕ) (h₁ : 0 < y) (h₂ : y < a) : y ∈ F (2*(k+1)) := by
    apply Finset.mem_union_left
    apply (hopen _ y).mpr
    unfold Near
    omega
  have covered (y : ℕ) (hy : y < n) (hz : y ≠ 0) (hg : y ≠ gap) :
      y ∈ F (2*(k+1)) ∨ ∃ j < k+1, Near (center a p j) y (2*j+1) := by
    by_cases h : y < a
    · exact Or.inl (middle y (by omega) h)
    · exact Or.inr (tile hp (by omega) (by omega) hg)
  apply schedule k F (spreads_ignite (spreads_ignite (spreads_empty n) t) x)
    (center a p) (if Near x 0 (2*(k+1)) then gap else 0) hc
  intro y hy hne
  classical
  split at hne
  · rename_i hd
    by_cases h : y = 0
    · subst y
      exact Or.inl (Finset.mem_union_right _ (mem_ball.mpr ⟨hy, hd⟩))
    · exact covered y hy h hne
  · rename_i hd
    have hb := hchoice.resolve_left hd
    by_cases h : y = gap
    · subst y
      exact Or.inl (Finset.mem_union_right _ (mem_ball.mpr ⟨hy, hb⟩))
    · exact covered y hy hne h

/-- On every indicated path Burner forces completion by round t. -/
theorem even_family_wins (t : ℕ) (he : Even t) (ht : 4 ≤ t) :
    burnerWins (order t) t := by
  obtain ⟨m,hm⟩ := he
  obtain ⟨k,hk⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
  rw [show t = 2*(k+1)+2 by omega]
  exact family_strategy k

#print axioms even_family_wins

/-- An ignition at an unburned neighbor of the fire contributes at most one
additional vertex to each later projected interval union. -/
private theorem adjacent_choice {n seed r : ℕ} {F : Fire} (hF : Spreads n F)
    (hs : seed < n) (hseed : seed ∈ F 1) :
    ∃ x, Legal n F x ∧ (ignite n F x r).card ≤ (F (r+1)).card + 1 := by
  classical
  have nextTo (x z : ℕ) (hz : z ∈ F 1) (hd : Near z x 1) :
      (ignite n F x r).card ≤ (F (r+1)).card + 1 := by
    let e := if z ≤ x then x+r else x-r
    have hsub : ignite n F x r ⊆ insert e (F (r+1)) := by
      intro y hy
      rcases Finset.mem_union.mp hy with h | h
      · exact Finset.mem_insert_of_mem h
      obtain ⟨hyn,hxy⟩ := mem_ball.mp h
      by_cases he : y = e
      · exact Finset.mem_insert.mpr (Or.inl he)
      apply Finset.mem_insert_of_mem
      rw [Nat.add_comm r 1]
      apply hF 1 r z y hz hyn
      unfold Near at *
      dsimp [e] at he
      split at he <;> omega
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  by_cases hall : ∀ y < n, y ∈ F 1
  · exact ⟨seed, ⟨hs,Or.inr hall⟩,nextTo seed seed hseed (by simp [Near])⟩
  by_cases hzero : 0 ∈ F 1
  · have out : ∃ y, y < n ∧ y ∉ F 1 := by push Not at hall; exact hall
    let x := Nat.find out
    have hx : x < n ∧ x ∉ F 1 := Nat.find_spec out
    have hpos : 0 < x := by
      by_contra h
      have he : x = 0 := by omega
      exact hx.2 (he ▸ hzero)
    have hz : x-1 ∈ F 1 := by
      by_contra h
      exact Nat.find_min out (m := x-1) (by change x-1 < x; omega) ⟨by omega,h⟩
    exact ⟨x,⟨hx.1,Or.inl hx.2⟩,nextTo x (x-1) hz (by simp only [Near]; omega)⟩
  · have inside : ∃ z, z < n ∧ z ∈ F 1 := ⟨seed,hs,hseed⟩
    let z := Nat.find inside
    have hz : z < n ∧ z ∈ F 1 := Nat.find_spec inside
    have hpos : 0 < z := by
      by_contra h
      have he : z = 0 := by omega
      exact hzero (he ▸ hz.2)
    have hx : z-1 ∉ F 1 := fun h =>
      Nat.find_min inside (m := z-1) (by change z-1 < z; omega) ⟨by omega,h⟩
    exact ⟨z-1,⟨by omega,Or.inl hx⟩,nextTo (z-1) z hz.2 (by simp only [Near]; omega)⟩

private theorem ignite_card (n x r : ℕ) (F : Fire) :
    (ignite n F x r).card ≤ (F (r+1)).card + (2*r+1) := by
  apply (Finset.card_union_le _ _).trans
  simp only [ball, Nat.card_Ico]
  omega

private theorem terminal_card {n : ℕ} {S : Finset ℕ} (h : ∀ y < n, y ∈ S) :
    n ≤ S.card := by
  have hsub : Finset.range n ⊆ S := fun y hy => h y (Finset.mem_range.mp hy)
  simpa using Finset.card_le_card hsub

private theorem odd_capacity {n : ℕ} (k : ℕ) (F : Fire) (hF : Spreads n F)
    (win : Wins n (2*k+1) true F) :
    n ≤ (F (2*k+1)).card + (2*k*k+4*k+1) := by
  induction k generalizing F with
  | zero =>
    obtain ⟨x,_,h⟩ := win
    exact (terminal_card h).trans (ignite_card n x 0 F)
  | succ k ih =>
    obtain ⟨x,hx,w⟩ := win
    let A := ignite n F x
    have hA := spreads_ignite hF x
    have hseed : x ∈ A 1 := Finset.mem_union_right _ (mem_ball.mpr ⟨hx.1, by simp [Near]⟩)
    obtain ⟨z,hz,hbound⟩ := adjacent_choice (r := 2*k+1) hA hx.1 hseed
    have hwin : Wins n (2*k+1) true (ignite n A z) := by
      have h : Wins n ((2*k+1)+1) false A := by
        exact w
      exact h z hz
    have hind := ih _ (spreads_ignite hA z) hwin
    have hburn := ignite_card n x (2*k+1+1) F
    change (A (2*k+1+1)).card ≤ _ at hburn
    rw [show 2*(k+1)+1 = (2*k+1+1)+1 by omega]
    nlinarith

private theorem wins_extend {n : ℕ} (hn : 0 < n) (r : ℕ) (b : Bool) (F : Fire)
    (hF : Spreads n F) (h : Wins n r b F) : Wins n (r+1) b F := by
  induction r generalizing b F with
  | zero =>
    have full : ∀ y < n, y ∈ F 1 := fun y hy =>
      hF 0 1 y y (h y hy) hy (by simp [Near])
    cases b
    · exact fun x _ y hy => Finset.mem_union_left _ (full y hy)
    · exact ⟨0,⟨hn,Or.inr full⟩,fun y hy => Finset.mem_union_left _ (full y hy)⟩
  | succ r ih =>
    cases b
    · exact fun x hx => ih true _ (spreads_ignite hF x) (h x hx)
    · obtain ⟨x,hx,hw⟩ := h
      exact ⟨x,hx,ih false _ (spreads_ignite hF x) hw⟩

/-- The optimal duration is r if the minimizer can meet precisely this first deadline. -/
def IsValue (n r : ℕ) := burnerWins n r ∧ ∀ s < r, ¬ burnerWins n s

/-- Exact optimal play for the entire family of paths. -/
theorem even_family_value (t : ℕ) (he : Even t) (ht : 4 ≤ t) : IsValue (order t) t := by
  refine ⟨even_family_wins t he ht, ?_⟩
  intro s hs hwin
  obtain ⟨m,hm⟩ := he
  let k := m-1
  have hk : t = 2*k+2 := by dsimp [k]; omega
  have hn : 0 < order t := by simp [order]
  have mono : Monotone (fun r => burnerWins (order t) r) :=
    monotone_nat_of_le_succ (fun r hw => wins_extend hn r true _ (spreads_empty _) hw)
  have hw := mono (show s ≤ 2*k+1 by omega) hwin
  have hb := odd_capacity k _ (spreads_empty _) hw
  simp only [Finset.card_empty,zero_add] at hb
  rw [hk, order] at hb
  have hdiv : (2*k+2)*(2*k+2+1)/2 = (k+1)*(2*k+3) := by
    rw [show (2*k+2)*(2*k+2+1) = 2*((k+1)*(2*k+3)) by ring, Nat.mul_div_cancel_left _ (by decide : 0<2)]
  rw [hdiv] at hb
  nlinarith

/-- Integer form of the two ceiling inequalities in Question 22. -/
noncomputable def question22By (n r : ℕ) : Prop := by
  classical
  exact if ∃ k ≥ 2, 2*n = k*(k+1)+2 then 2*n+1 ≤ (r+1)^2 else 2*n ≤ r*(r+1)

theorem question22_even_family (t : ℕ) (he : Even t) (ht : 4 ≤ t) :
    IsValue (order t) t ∧ ¬ question22By (order t) t ∧ question22By (order t) (t+1) := by
  refine ⟨even_family_value t he ht, ?_⟩
  obtain ⟨m,hm⟩ := he
  have twice : 2*order t = t*(t+1)+4 := by
    rw [order,show t*(t+1) = 2*(m*(t+1)) by rw [hm]; ring,
      Nat.mul_div_cancel_left _ (by decide : 0<2)]
    ring
  have regular : ¬ ∃ k ≥ 2, 2*order t = k*(k+1)+2 := by
    rintro ⟨k, _, hk⟩
    by_cases h : k ≤ t
    · have hprod := Nat.mul_le_mul h (Nat.succ_le_succ h)
      nlinarith
    · have h' : t+1 ≤ k := by omega
      have hprod := Nat.mul_le_mul h' (Nat.succ_le_succ h')
      nlinarith
  simp only [question22By,ite_eq_right regular,twice]
  constructor <;> nlinarith

theorem path_twelve : IsValue 12 4 ∧ ¬ question22By 12 4 ∧ question22By 12 5 :=
  question22_even_family 4 (by decide) (by decide)

#print axioms even_family_value
#print axioms question22_even_family
#print axioms path_twelve

end PathBurning
