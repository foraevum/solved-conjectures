import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.ByContra

/-!
# A nonshellable cut complex of a rectangular grid

In the ordinary 10-cut complex of the 3 by 5 grid, the link of the last
column consists of two vertex-disjoint paths of length two. The pairwise
shelling criterion therefore rules out every facet order. This gives a
counterexample to Conjecture 5.9 of *Topology of Cut complexes II*
(arXiv:2407.08158v1). Vertices below are numbered row by row, starting at 0.
-/

namespace BayerCutComplex59

abbrev Vertex := Fin 15
abbrev Face := Finset Vertex

/-- Horizontal and vertical unit steps, with five vertices in a row. -/
def grid : SimpleGraph Vertex where
  Adj a b :=
    (a.val / 5 = b.val / 5 ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) ∨
    (a.val + 5 = b.val ∨ b.val + 5 = a.val)
  symm := ⟨by rintro a b h; grind⟩
  loopless := ⟨by rintro a h; omega⟩

instance (a b : Vertex) : Decidable (grid.Adj a b) := by unfold grid; infer_instance

/-- Facets of the ordinary cut complex are complements of disconnected induced
subgraphs with the specified number of vertices. Their subsets are its faces. -/
def CutFacet (k : ℕ) (F : Face) : Prop :=
  Fᶜ.card = k ∧ ¬ (grid.induce (Fᶜ : Face)).Connected

def lastColumn : Face := {4, 9, 14}

def leftEdges : Finset Face := {{1, 5}, {5, 11}}
def rightEdges : Finset Face := {{2, 8}, {8, 12}}

/-- The standard pairwise criterion for a shelling of a pure facet family.
This is Definition 2.2 of the paper. Distinct ranks order the finite family. -/
def Shellable {V : Type*} [DecidableEq V] (facet : Finset V → Prop) : Prop :=
  ∃ rank : Finset V → ℕ, Set.InjOn rank {F | facet F} ∧
    ∀ F G, facet F → facet G → rank F < rank G →
      ∃ H, facet H ∧ rank H < rank G ∧ F ∩ G ⊆ H ∧ (G \ H).card = 1

/-- Read a list from right to left, attaching each vertex along at least one
edge to the previously visited vertices. -/
private def attaches : List Vertex → Bool
  | [] => true
  | a :: l => attaches l && (l.isEmpty || l.any (fun b => decide (grid.Adj a b)))

private theorem connected_of_attaches {l : List Vertex} (hne : l ≠ [])
    (h : attaches l = true) : (grid.induce (l.toFinset : Set Vertex)).Connected := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have hs : (grid.induce ({a} : Set Vertex)).Preconnected := .of_subsingleton
    by_cases he : l = []
    · subst l
      have eqs : (([a] : List Vertex).toFinset : Set Vertex) = {a} := by ext v; simp
      rw [eqs]
      exact .of_subsingleton
    · obtain ⟨hl, hb⟩ := Bool.and_eq_true_iff.mp h
      have hex : ∃ b ∈ l, grid.Adj a b := by
        simpa [List.isEmpty_iff, he] using hb
      obtain ⟨b, hbl, hab⟩ := hex
      have hu := grid.connected_induce_union hs (ih he hl).preconnected
        (Set.mem_singleton a) (show b ∈ (l.toFinset : Set Vertex) by simpa using hbl) hab
      have eqs : ((a :: l).toFinset : Set Vertex) = {a} ∪ (l.toFinset : Set Vertex) := by
        ext v
        simp
      rw [eqs]
      exact hu

/-- Five spanning orders on the 3 by 4 rectangle. After removing two
vertices, a successful restricted order certifies connectivity. -/
private def orders : List (List Vertex) := [
  [13, 3, 8, 0, 10, 12, 2, 5, 7, 11, 6, 1],
  [0, 1, 5, 10, 2, 3, 8, 7, 6, 13, 11, 12],
  [13, 12, 11, 10, 8, 7, 6, 5, 3, 2, 1, 0],
  [10, 11, 12, 13, 5, 6, 7, 8, 0, 1, 2, 3],
  [3, 2, 1, 0, 8, 7, 6, 5, 13, 12, 11, 10]]

private def spans (F : Face) (l : List Vertex) : Bool :=
  let kept := l.filter (fun v => decide (v ∉ F))
  !kept.isEmpty && (kept.toFinset == Fᶜ) && attaches kept

private theorem connected_of_spans {F : Face} {l : List Vertex}
    (h : spans F l = true) : (grid.induce (Fᶜ : Face)).Connected := by
  let kept := l.filter (fun v => decide (v ∉ F))
  have hs : (kept ≠ [] ∧ kept.toFinset = Fᶜ) ∧ attaches kept = true := by
    simpa [spans, kept, Bool.and_eq_true, List.isEmpty_iff] using h
  rw [← hs.1.2]
  exact connected_of_attaches hs.1.1 hs.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem spanning_certificate :
    ∀ a b : Vertex, a < b → a ∉ lastColumn → b ∉ lastColumn →
      ({a, b} : Face) ∉ leftEdges → ({a, b} : Face) ∉ rightEdges →
      orders.any (spans (lastColumn ∪ {a, b})) = true := by
  decide

private theorem disconnected_of_isolated {F : Face} {u v : Vertex}
    (hu : u ∉ F) (hv : v ∉ F) (hne : u ≠ v)
    (hi : ∀ w, w ∉ F → ¬ grid.Adj u w) : ¬ (grid.induce (Fᶜ : Face)).Connected := by
  let x : (Fᶜ : Face) := ⟨u, Finset.mem_compl.mpr hu⟩
  let y : (Fᶜ : Face) := ⟨v, Finset.mem_compl.mpr hv⟩
  intro hc
  have hxy : x ≠ y := fun e => hne (congrArg Subtype.val e)
  obtain ⟨w, hw⟩ := (hc x y).nonempty_neighborSet_left hxy
  exact hi w.val (Finset.mem_compl.mp w.property) hw

private theorem four_facets {e : Face} (he : e ∈ leftEdges ∨ e ∈ rightEdges) :
    CutFacet 10 (lastColumn ∪ e) := by
  have cert : ∀ t ∈ leftEdges ∪ rightEdges, (lastColumn ∪ t)ᶜ.card = 10 ∧
      ∃ u v : Vertex, u ∉ lastColumn ∪ t ∧ v ∉ lastColumn ∪ t ∧ u ≠ v ∧
        ∀ w, w ∉ lastColumn ∪ t → ¬ grid.Adj u w := by
    intro t ht
    simp only [Finset.mem_union, leftEdges, rightEdges, Finset.mem_insert,
      Finset.mem_singleton] at ht
    rcases ht with (rfl | rfl) | (rfl | rfl) <;> decide
  obtain ⟨hn, u, v, hu, hv, hne, hi⟩ := cert e (Finset.mem_union.mpr he)
  exact ⟨hn, disconnected_of_isolated hu hv hne hi⟩

/-- The facets containing the last column are precisely its four extensions
by edges of the two paths. -/
theorem facets_above_column (F : Face) :
    CutFacet 10 F ∧ lastColumn ⊆ F ↔
      ∃ e, (e ∈ leftEdges ∨ e ∈ rightEdges) ∧ F = lastColumn ∪ e := by
  constructor
  · rintro ⟨⟨hc, hd⟩, hcol⟩
    have hF : F.card = 5 := by
      rw [Finset.card_compl, Fintype.card_fin] at hc
      omega
    have hrem : (F \ lastColumn).card = 2 := by
      rw [Finset.card_sdiff_of_subset hcol, hF]
      decide
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hrem
    have hmem : ({a, b} : Face) ∈ leftEdges ∨ ({a, b} : Face) ∈ rightEdges := by
      by_contra! hbad
      have hma : a ∈ F \ lastColumn := by rw [hpair]; simp
      have hmb : b ∈ F \ lastColumn := by rw [hpair]; simp
      have ha := (Finset.mem_sdiff.mp hma).2
      have hb := (Finset.mem_sdiff.mp hmb).2
      have hs : orders.any (spans (lastColumn ∪ {a, b})) = true := by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact spanning_certificate a b hlt ha hb hbad.1 hbad.2
        · rw [Finset.pair_comm]
          exact spanning_certificate b a hgt hb ha
            (by simpa [Finset.pair_comm b a] using hbad.1)
            (by simpa [Finset.pair_comm b a] using hbad.2)
      obtain ⟨l, _, hl⟩ := List.any_eq_true.mp hs
      rw [← hpair, Finset.union_sdiff_of_subset hcol] at hl
      exact hd (connected_of_spans hl)
    exact ⟨{a, b}, hmem, by rw [← hpair, Finset.union_sdiff_of_subset hcol]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨four_facets he, Finset.subset_union_left⟩

/-- Facets of the link, obtained by deleting the fixed face from its cofacets. -/
def LinkFacet (A e : Face) : Prop :=
  ∃ F, CutFacet 10 F ∧ A ⊆ F ∧ e = F \ A

/-- The link has exactly the edges 1-5, 5-11, 2-8 and 8-12. -/
theorem column_link (e : Face) : LinkFacet lastColumn e ↔ e ∈ leftEdges ∨ e ∈ rightEdges := by
  have hdis : ∀ t ∈ leftEdges ∪ rightEdges, Disjoint lastColumn t := by
    intro t ht
    simp only [Finset.mem_union, leftEdges, rightEdges, Finset.mem_insert,
      Finset.mem_singleton] at ht
    rcases ht with (rfl | rfl) | (rfl | rfl) <;> decide
  constructor
  · rintro ⟨F, hF, hcol, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (facets_above_column F).mp ⟨hF, hcol⟩
    rwa [Finset.union_sdiff_cancel_left (hdis t (Finset.mem_union.mpr ht))]
  · intro he
    exact ⟨lastColumn ∪ e, four_facets he, Finset.subset_union_left,
      (Finset.union_sdiff_cancel_left (hdis e (Finset.mem_union.mpr he))).symm⟩

/-- If the facets above a face split into two nonempty groups with no
codimension-one adjacency across them, a shelling is impossible. Consider
the first facet of each group and apply the pairwise criterion to the later
one. The earlier witness must contain their common face. -/
theorem not_shellable_of_separated_cofacets {V : Type*} [DecidableEq V]
    {facet : Finset V → Prop} (A : Finset V) (L R : Finset (Finset V))
    (hL : L.Nonempty) (hR : R.Nonempty)
    (cover : ∀ F, facet F ∧ A ⊆ F ↔ F ∈ L ∨ F ∈ R)
    (sep : ∀ F ∈ L, ∀ G ∈ R, 1 < (F \ G).card ∧ 1 < (G \ F).card) :
    ¬ Shellable facet := by
  rintro ⟨rank, hinj, shell⟩
  obtain ⟨F, hF, hminF⟩ := L.exists_min_image rank hL
  obtain ⟨G, hG, hminG⟩ := R.exists_min_image rank hR
  have hFa := (cover F).mpr (.inl hF)
  have hGa := (cover G).mpr (.inr hG)
  have witness {X Y} (hX : facet X ∧ A ⊆ X) (hY : facet Y ∧ A ⊆ Y)
      (lt : rank X < rank Y) :
      ∃ H, (H ∈ L ∨ H ∈ R) ∧ rank H < rank Y ∧ (Y \ H).card = 1 := by
    obtain ⟨H, hH, hlt, hsub, hdiff⟩ := shell X Y hX.1 hY.1 lt
    exact ⟨H, (cover H).mp ⟨hH, (Finset.subset_inter hX.2 hY.2).trans hsub⟩, hlt, hdiff⟩
  rcases lt_trichotomy (rank F) (rank G) with h | h | h
  · obtain ⟨H, hH | hH, ht, hd⟩ := witness hFa hGa h
    · exact (Nat.ne_of_gt (sep H hH G hG).2) hd
    · exact (Nat.not_lt_of_ge (hminG H hH)) ht
  · have heq := hinj hFa.1 hGa.1 h
    subst G
    simpa using (sep F hF F hG).1
  · obtain ⟨H, hH | hH, ht, hd⟩ := witness hGa hFa h
    · exact (Nat.not_lt_of_ge (hminF H hH)) ht
    · exact (Nat.ne_of_gt (sep F hF H hH).1) hd

/-- The two path components have no common shelling order. -/
theorem column_link_not_shellable : ¬ Shellable (LinkFacet lastColumn) := by
  apply not_shellable_of_separated_cofacets ∅ leftEdges rightEdges
  · decide
  · decide
  · intro F
    simp [column_link]
  · intro F hF G hG
    simp only [leftEdges, rightEdges, Finset.mem_insert, Finset.mem_singleton] at hF hG
    rcases hF with rfl | rfl <;> rcases hG with rfl | rfl <;> decide

/-- The 10-cut complex of the 3 by 5 grid is not shellable. -/
theorem grid_cut_not_shellable : ¬ Shellable (CutFacet 10) := by
  let lift (edges : Finset Face) := edges.image (fun e => lastColumn ∪ e)
  apply not_shellable_of_separated_cofacets lastColumn (lift leftEdges) (lift rightEdges)
  · decide
  · decide
  · intro F
    rw [facets_above_column]
    simp only [lift, Finset.mem_image]
    constructor
    · rintro ⟨e, he | he, rfl⟩
      · exact .inl ⟨e, he, rfl⟩
      · exact .inr ⟨e, he, rfl⟩
    · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
      · exact ⟨e, .inl he, rfl⟩
      · exact ⟨e, .inr he, rfl⟩
  · intro F hF G hG
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hG
    simp only [leftEdges, rightEdges, Finset.mem_insert, Finset.mem_singleton] at hf hg
    rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> decide

/-- The counterexample lies in the stated range 3 ≤ k ≤ mn - 3. -/
theorem conjecture_59_counterexample :
    3 ≤ (10 : ℕ) ∧ 10 ≤ 3 * 5 - 3 ∧ ¬ Shellable (CutFacet 10) :=
  ⟨by decide, by decide, grid_cut_not_shellable⟩

#print axioms facets_above_column
#print axioms column_link
#print axioms not_shellable_of_separated_cofacets
#print axioms column_link_not_shellable
#print axioms grid_cut_not_shellable
#print axioms conjecture_59_counterexample

end BayerCutComplex59
