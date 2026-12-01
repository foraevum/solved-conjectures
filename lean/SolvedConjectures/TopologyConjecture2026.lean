import Mathlib

/-! A finite forbidden-subtree criterion for shedding vertices in links. -/

namespace TopologyConjecture2026

/-! ## Connected obstructions for higher independence -/

variable {V : Type*} [Fintype V]

/-- Each component of the induced subgraph has at most `r` vertices. -/
def RIndependent (G : SimpleGraph V) (r : ℕ) (S : Finset V) : Prop :=
  ∀ C : (G.induce (S : Set V)).ConnectedComponent, C.supp.ncard ≤ r

/-- A connected induced set of the first forbidden size. -/
def Obstruction (G : SimpleGraph V) (r : ℕ) (D : Finset V) : Prop :=
  D.card = r + 1 ∧ (G.induce (D : Set V)).Connected

omit [Fintype V] in
private theorem connected_image_subtype (G : SimpleGraph V) (S : Set V) (T : Set S)
    (h : ((G.induce S).induce T).Connected) :
    (G.induce (Subtype.val '' T)).Connected := by
  let f : ((G.induce S).induce T) →g (G.induce (Subtype.val '' T)) :=
    { toFun := fun u => ⟨u.val.val, u.val, u.property, rfl⟩
      map_rel' := fun hxy => hxy }
  exact h.map f (by rintro ⟨_, u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩)

private theorem component_bound_iff (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    RIndependent G r S ↔
      ∀ D : Finset V, D ⊆ S → (G.induce (D : Set V)).Connected → D.card ≤ r := by
  classical
  constructor
  · intro h D hDS hc
    obtain ⟨v⟩ := hc.nonempty
    let w : (S : Set V) := ⟨v.val, hDS v.property⟩
    let C := (G.induce (S : Set V)).connectedComponentMk w
    have hsub : (D : Set V) ⊆ Subtype.val '' C.supp := by
      intro u hu
      refine ⟨⟨u, hDS hu⟩, ?_, rfl⟩
      exact SimpleGraph.ConnectedComponent.sound <|
        (hc.preconnected ⟨u, hu⟩ v).map (G.induceHomOfLE hDS).toHom
    have hcard := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset, Set.ncard_image_of_injective _ Subtype.val_injective] at hcard
    exact hcard.trans (h C)
  · intro h C
    let T : Set V := Subtype.val '' C.supp
    have hc : (G.induce T).Connected :=
      connected_image_subtype G (S : Set V) C.supp C.connected_toSimpleGraph
    have hs : T.toFinset ⊆ S := by
      intro u hu
      obtain ⟨w, _, rfl⟩ := Set.mem_toFinset.mp hu
      exact w.property
    have hco : (T.toFinset : Set V) = T := Set.ext (fun _ => Set.mem_toFinset)
    have hd := h T.toFinset hs (hco.symm ▸ hc)
    rw [← Set.ncard_eq_toFinset_card' T] at hd
    exact (Set.ncard_image_of_injective C.supp Subtype.val_injective) ▸ hd

private theorem connected_subset_card (G : SimpleGraph V) (k : ℕ) (hk : 0 < k)
    (D : Finset V) (hc : (G.induce (D : Set V)).Connected) (hd : k ≤ D.card) :
    ∃ T : Finset V, T ⊆ D ∧ T.card = k ∧ (G.induce (T : Set V)).Connected := by
  classical
  by_cases he : D.card = k
  · exact ⟨D, Finset.Subset.rfl, he, hc⟩
  have hlarge : 1 < Fintype.card (D : Set V) := by
    simpa using (show 1 < D.card by omega)
  let : Nontrivial (D : Set V) := Fintype.one_lt_card_iff_nontrivial.mp hlarge
  obtain ⟨v, hv⟩ := hc.exists_connected_induce_compl_singleton_of_finite_nontrivial
  have him : Subtype.val '' ({v}ᶜ : Set (D : Set V)) = (D.erase v.val : Set V) := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact Finset.mem_erase.mpr ⟨fun e => hw (Subtype.ext e), w.property⟩
    · intro hu
      obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hu
      exact ⟨⟨u, hm⟩, fun e => hn (congrArg Subtype.val e), rfl⟩
  have hnext := connected_image_subtype G (D : Set V) {v}ᶜ hv
  rw [him] at hnext
  have hcard := Finset.card_erase_of_mem v.property
  obtain ⟨U, hU, hkU, hcU⟩ := connected_subset_card G k hk (D.erase v.val) hnext (by omega)
  exact ⟨U, hU.trans (Finset.erase_subset _ _), hkU, hcU⟩
termination_by D.card
decreasing_by classical exact Finset.card_erase_lt_of_mem v.property

theorem rIndependent_iff_avoids (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    RIndependent G r S ↔ ∀ D, Obstruction G r D → ¬ D ⊆ S := by
  rw [component_bound_iff]
  constructor
  · intro h D ho hs
    obtain ⟨hcard, hc⟩ := ho
    have := h D hs hc
    omega
  · intro h D hs hc
    by_contra! hr
    obtain ⟨U, hU, hk, hu⟩ := connected_subset_card G (r + 1) (by omega) D hc (by omega)
    exact h U ⟨hk, hu⟩ (hU.trans hs)

#print axioms rIndependent_iff_avoids

/-! ## Distances within overlapping obstructions -/

section Distances

variable {V : Type*} {G : SimpleGraph V} {r : ℕ}

/-- Any two vertices in a connected induced set of size at most `r + 1` are at distance at most `r`. -/
theorem connected_finset_distance {D : Finset V} {x y : V}
    (hD : (G.induce (D : Set V)).Connected) (hcard : D.card ≤ r + 1)
    (hx : x ∈ D) (hy : y ∈ D) : G.Reachable x y ∧ G.dist x y ≤ r := by
  classical
  obtain ⟨p, hp⟩ := hD.exists_isPath ⟨x, hx⟩ ⟨y, hy⟩
  let q : G.Walk x y := p.map (SimpleGraph.Embedding.induce (G := G) (D : Set V)).toHom
  have hlen : q.length = p.length := SimpleGraph.Walk.length_map _ _
  have hbound : p.length < D.card := by simpa using hp.length_lt
  exact ⟨q.reachable, (SimpleGraph.dist_le q).trans (by omega)⟩

/-- Two connected sets of size at most `r + 1` meeting at `z` give a `2 * r` distance bound. -/
theorem two_connected_finsets_distance {A B : Finset V} {x z y : V}
    (hA : (G.induce (A : Set V)).Connected) (hB : (G.induce (B : Set V)).Connected)
    (hAc : A.card ≤ r + 1) (hBc : B.card ≤ r + 1)
    (hx : x ∈ A) (hzA : z ∈ A) (hzB : z ∈ B) (hy : y ∈ B) :
    G.Reachable x y ∧ G.dist x y ≤ 2 * r := by
  obtain ⟨h₁, d₁⟩ := connected_finset_distance hA hAc hx hzA
  obtain ⟨h₂, d₂⟩ := connected_finset_distance hB hBc hzB hy
  have h := h₁.dist_triangle_left y
  exact ⟨h₁.trans h₂, by omega⟩

/-- A chain of three intersecting connected sets gives a `3 * r` distance bound. -/
theorem three_connected_finsets_distance {A B C : Finset V} {x z w y : V}
    (hA : (G.induce (A : Set V)).Connected) (hB : (G.induce (B : Set V)).Connected)
    (hC : (G.induce (C : Set V)).Connected)
    (hAc : A.card ≤ r + 1) (hBc : B.card ≤ r + 1) (hCc : C.card ≤ r + 1)
    (hx : x ∈ A) (hzA : z ∈ A) (hzB : z ∈ B) (hwB : w ∈ B) (hwC : w ∈ C) (hy : y ∈ C) :
    G.Reachable x y ∧ G.dist x y ≤ 3 * r := by
  obtain ⟨h₁, d₁⟩ := two_connected_finsets_distance hA hB hAc hBc hx hzA hzB hwB
  obtain ⟨h₂, d₂⟩ := connected_finset_distance hC hCc hwC hy
  have h := h₁.dist_triangle_left y
  exact ⟨h₁.trans h₂, by omega⟩

#print axioms connected_finset_distance
#print axioms two_connected_finsets_distance
#print axioms three_connected_finsets_distance

end Distances

/-! ## Local certificates for shedding in a link -/

section Certificates

variable {V : Type*} [DecidableEq V]

/-- A face avoids every forbidden set. -/
def Avoids (bad : Finset V → Prop) (S : Finset V) : Prop :=
  ∀ D, bad D → ¬ D ⊆ S

/-- Face predicate for the link at a prescribed face. -/
def LinkFace (P : Finset V → Prop) (A F : Finset V) : Prop :=
  Disjoint A F ∧ P (A ∪ F)

/-- The candidate is a vertex of the link, and no facet of its deletion
extends by the candidate. Maximality is with respect to inclusion. -/
def SheddingInLink (P : Finset V → Prop) (A : Finset V) (v : V) : Prop :=
  LinkFace P A {v} ∧ ∀ F,
    Maximal (fun U => LinkFace P A U ∧ v ∉ U) F → ¬ LinkFace P A (insert v F)

/-- The deletion/link test used here is also the deletion-facet criterion:
every maximal face after deleting the vertex is maximal in the whole link. -/
theorem shedding_iff_deletion_facets (P : Finset V → Prop)
    (hereditary : ∀ {S T : Finset V}, S ⊆ T → P T → P S) (A : Finset V) (v : V) :
    SheddingInLink P A v ↔ LinkFace P A {v} ∧
      ∀ F, Maximal (fun U => LinkFace P A U ∧ v ∉ U) F → Maximal (LinkFace P A) F := by
  constructor
  · rintro ⟨hv, hn⟩
    refine ⟨hv, fun F hF => ⟨hF.1.1, ?_⟩⟩
    intro H hH hFH
    by_cases hvH : v ∈ H
    · have hsub : insert v F ⊆ H := Finset.insert_subset hvH hFH
      exact False.elim (hn F hF
        ⟨hH.1.mono_right hsub, hereditary (Finset.union_subset_union_right hsub) hH.2⟩)
    · exact hF.2 ⟨hH, hvH⟩ hFH
  · rintro ⟨hv, hm⟩
    refine ⟨hv, fun F hF hadd => ?_⟩
    exact hF.1.2 ((hm F hF).2 hadd (Finset.subset_insert v F) (Finset.mem_insert_self ..))

#print axioms shedding_iff_deletion_facets

/-- Vertices reached from the candidate through two intersecting forbidden sets. -/
def TwoSteps (bad : Finset V → Prop) (v y : V) : Prop :=
  ∃ D E x, bad D ∧ v ∈ D ∧ x ∈ D ∧ bad E ∧ x ∈ E ∧ y ∈ E

/-- The seed fixes one absent vertex of each forbidden set through the candidate.
A second forbidden set forces that absence in every extension of the seed. -/
def BlockerCertificate (bad : Finset V → Prop) (A : Finset V) (v : V) : Prop :=
  ∃ B : Finset V, v ∉ B ∧ (∀ y ∈ B, TwoSteps bad v y) ∧
    Avoids bad (insert v (A ∪ B)) ∧
    ∀ D, bad D → v ∈ D →
      ∃ x ∈ D, x ≠ v ∧ x ∉ A ∪ B ∧
        ∃ E, bad E ∧ v ∉ E ∧ x ∈ E ∧ E.erase x ⊆ A ∪ B

omit [DecidableEq V] in
private theorem avoids_mono {bad : Finset V → Prop} {S T : Finset V}
    (h : Avoids bad T) (hst : S ⊆ T) : Avoids bad S :=
  fun D hD hDS => h D hD (hDS.trans hst)

private theorem certificate_of_facet {bad : Finset V → Prop} {A F : Finset V} {v : V}
    (hF : Maximal (fun U => LinkFace (Avoids bad) A U ∧ v ∉ U) F)
    (hplus : LinkFace (Avoids bad) A (insert v F)) : BlockerCertificate bad A v := by
  classical
  let B := F.filter (TwoSteps bad v)
  have hBF : B ⊆ F := Finset.filter_subset ..
  have hvF := hF.1.2
  have hvA : v ∉ A := fun hv => Finset.disjoint_left.mp hplus.1 hv (by simp)
  have hsafe : Avoids bad (insert v (A ∪ F)) := by
    simpa only [Finset.union_insert] using hplus.2
  refine ⟨B, fun hv => hvF (hBF hv), fun y hy => (Finset.mem_filter.mp hy).2,
    avoids_mono hsafe (Finset.insert_subset_insert _ (Finset.union_subset_union_right hBF)), ?_⟩
  intro D hD hvD
  obtain ⟨x, hxD, hx⟩ := Finset.not_subset.mp (hsafe D hD)
  have hxv : x ≠ v := fun h => hx (h ▸ Finset.mem_insert_self ..)
  have hxAF : x ∉ A ∪ F := fun h => hx (Finset.mem_insert_of_mem h)
  have hxA : x ∉ A := fun h => hxAF (Finset.mem_union_left _ h)
  have hxF : x ∉ F := fun h => hxAF (Finset.mem_union_right _ h)
  have hbad : ¬ Avoids bad (A ∪ insert x F) := by
    intro h
    have hd : Disjoint A (insert x F) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨hxA, hF.1.1.1⟩
    have hv : v ∉ insert x F := by simp [Ne.symm hxv, hvF]
    have hsub := hF.2 (show LinkFace (Avoids bad) A (insert x F) ∧ v ∉ insert x F from
      ⟨⟨hd, h⟩, hv⟩) (Finset.subset_insert x F)
    exact hxF (hsub (Finset.mem_insert_self ..))
  simp only [Avoids, not_forall, not_not] at hbad
  obtain ⟨E, hE, hsub⟩ := hbad
  have hEin : E ⊆ insert x (A ∪ F) := by simpa only [Finset.union_insert] using hsub
  have hxE : x ∈ E := by
    by_contra h
    apply hF.1.1.2 E hE
    intro y hy
    exact (Finset.mem_insert.mp (hEin hy)).resolve_left (fun he => h (he ▸ hy))
  have hvE : v ∉ E := fun h => by
    rcases Finset.mem_insert.mp (hEin h) with he | hu
    · exact hxv he.symm
    · exact (Finset.mem_union.mp hu).elim hvA hvF
  refine ⟨x, hxD, hxv, fun h => hxAF (Finset.union_subset_union_right hBF h),
    E, hE, hvE, hxE, ?_⟩
  intro y hy
  obtain ⟨hyx, hyE⟩ := Finset.mem_erase.mp hy
  rcases Finset.mem_union.mp ((Finset.mem_insert.mp (hEin hyE)).resolve_left hyx) with hyA | hyF
  · exact Finset.mem_union_left _ hyA
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hyF, D, E, x, hD, hvD, hxD, hE, hxE, hyE⟩)

private theorem facet_of_certificate [Fintype V] {bad : Finset V → Prop} {A : Finset V}
    {v : V} (hvA : v ∉ A) (hc : BlockerCertificate bad A v) :
    ∃ F, Maximal (fun U => LinkFace (Avoids bad) A U ∧ v ∉ U) F ∧
      LinkFace (Avoids bad) A (insert v F) := by
  classical
  obtain ⟨B, hvB, _, hsafe, hblock⟩ := hc
  let P := fun U : Finset V => LinkFace (Avoids bad) A U ∧ v ∉ U
  have hinit : P (B \ A) := by
    refine ⟨⟨Finset.disjoint_sdiff, avoids_mono hsafe ?_⟩, fun h => hvB (Finset.mem_sdiff.mp h).1⟩
    exact (Finset.union_subset_union_right Finset.sdiff_subset).trans (Finset.subset_insert ..)
  let choices := Finset.univ.filter P
  obtain ⟨F, hbase, hmax⟩ := choices.exists_le_maximal
    (show B \ A ∈ choices from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinit⟩)
  have hF : Maximal P F := ⟨(Finset.mem_filter.mp hmax.1).2,
    fun U hU hFU => hmax.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩) hFU⟩
  have hAB : A ∪ B ⊆ A ∪ F := by
    intro y hy
    by_cases h : y ∈ A
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (hbase (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_union.mp hy).resolve_left h, h⟩))
  refine ⟨F, hF, (Finset.disjoint_insert_right.mpr ⟨hvA, hF.1.1.1⟩), ?_⟩
  rw [Finset.union_insert]
  intro D hD hsub
  by_cases hvD : v ∈ D
  · obtain ⟨x, hxD, hxv, _, E, hE, _, _, hrest⟩ := hblock D hD hvD
    have hxAF := (Finset.mem_insert.mp (hsub hxD)).resolve_left hxv
    apply hF.1.1.2 E hE
    intro y hy
    by_cases he : y = x
    · simpa [he] using hxAF
    · exact hAB (hrest (Finset.mem_erase.mpr ⟨he, hy⟩))
  · apply hF.1.1.2 D hD
    intro y hy
    exact (Finset.mem_insert.mp (hsub hy)).resolve_left (fun he => hvD (he ▸ hy))

/-- A facet-free local characterization, including the test for link vertices. -/
theorem shedding_iff_no_blocker [Fintype V] (bad : Finset V → Prop) (A : Finset V) (v : V) :
    SheddingInLink (Avoids bad) A v ↔
      LinkFace (Avoids bad) A {v} ∧ ¬ BlockerCertificate bad A v := by
  constructor
  · rintro ⟨hv, he⟩
    refine ⟨hv, fun hc => ?_⟩
    obtain ⟨F, hF, hplus⟩ := facet_of_certificate
      (fun h => Finset.disjoint_left.mp hv.1 h (Finset.mem_singleton_self _)) hc
    exact he F hF hplus
  · rintro ⟨hv, hc⟩
    exact ⟨hv, fun _ hF hplus => hc (certificate_of_facet hF hplus)⟩

#print axioms shedding_iff_no_blocker

/-- The same connected-set test works on every finite simple graph. -/
theorem graph_shedding_iff [Fintype V] (G : SimpleGraph V) (r : ℕ) (A : Finset V) (v : V) :
    SheddingInLink (RIndependent G r) A v ↔
      v ∉ A ∧ RIndependent G r (insert v A) ∧ ¬ BlockerCertificate (Obstruction G r) A v := by
  have h : RIndependent G r = Avoids (Obstruction G r) :=
    funext fun S => propext (rIndependent_iff_avoids G r S)
  rw [h, shedding_iff_no_blocker]
  simp only [LinkFace, Finset.disjoint_singleton_right, Finset.union_singleton, and_assoc]

/-- Question 3.7, with its tree, positive parameter and prescribed-face hypotheses. -/
theorem question_3_7 [Fintype V] (T : SimpleGraph V) (_hT : T.IsTree)
    (r : ℕ) (_hr : 1 ≤ r) (A : Finset V) (_hA : RIndependent T r A) (v : V) :
    SheddingInLink (RIndependent T r) A v ↔
      v ∉ A ∧ RIndependent T r (insert v A) ∧ ¬ BlockerCertificate (Obstruction T r) A v :=
  graph_shedding_iff T r A v

#print axioms graph_shedding_iff
#print axioms question_3_7

end Certificates

/-! ## Restriction to the rooted ball -/

section Locality

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [DecidableEq α] [Fintype α] in
private theorem twoSteps_weakening {bad : Finset α → Prop} {W : Finset α} {v y : α}
    (h : TwoSteps (fun D => bad D ∧ D ⊆ W) v y) : TwoSteps bad v y := by
  obtain ⟨D, E, x, hD, hv, hx, hE, hxE, hy⟩ := h
  exact ⟨D, E, x, hD.1, hv, hx, hE.1, hxE, hy⟩

omit [Fintype α] in
private theorem region_safe {bad : Finset α → Prop} {A W B : Finset α} {v : α}
    (ha : Avoids bad A) (hB : ∀ y ∈ B, TwoSteps bad v y)
    (hW : ∀ D, bad D → (v ∈ D ∨ ∃ y ∈ D, TwoSteps bad v y) → D ⊆ W) :
    Avoids bad (insert v (A ∪ B)) ↔
      Avoids (fun D => bad D ∧ D ⊆ W) (insert v ((A ∩ W) ∪ B)) := by
  constructor
  · intro h D hD hsub
    apply h D hD.1
    intro u hu
    have := hsub hu
    simp_all only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
    tauto
  · intro h D hD hsub
    by_cases ht : v ∈ D ∨ ∃ y ∈ D, TwoSteps bad v y
    · have hDW := hW D hD ht
      apply h D ⟨hD, hDW⟩
      intro u hu
      have hi := hsub hu
      have hw := hDW hu
      simp_all only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
      tauto
    · apply ha D hD
      intro u hu
      rcases Finset.mem_insert.mp (hsub hu) with rfl | hu'
      · exact (ht (Or.inl hu)).elim
      rcases Finset.mem_union.mp hu' with huA | huB
      · exact huA
      · exact (ht (Or.inr ⟨u, hu, hB u huB⟩)).elim

omit [Fintype α] in
private theorem region_certificate {bad : Finset α → Prop} {A W : Finset α} {v : α}
    (ha : Avoids bad A)
    (hW : ∀ D, bad D → (v ∈ D ∨ ∃ y ∈ D, TwoSteps bad v y) → D ⊆ W) :
    BlockerCertificate bad A v ↔ BlockerCertificate (fun D => bad D ∧ D ⊆ W) (A ∩ W) v := by
  constructor
  · rintro ⟨B, hvB, hB, hsafe, hblock⟩
    refine ⟨B, hvB, ?_, (region_safe ha hB hW).mp hsafe, ?_⟩
    · intro y hy
      obtain ⟨D, E, x, hD, hv, hx, hE, hxE, hyE⟩ := hB y hy
      have hEw := hW E hE (.inr ⟨x, hxE, D, E, x, hD, hv, hx, hE, hxE, hxE⟩)
      exact ⟨D, E, x, ⟨hD, hW D hD (.inl hv)⟩, hv, hx, ⟨hE, hEw⟩, hxE, hyE⟩
    · intro D hD hv
      obtain ⟨x, hx, hxv, hxAB, E, hE, hvE, hxE, he⟩ := hblock D hD.1 hv
      have hEw := hW E hE (.inr ⟨x, hxE, D, E, x, hD.1, hv, hx, hE, hxE, hxE⟩)
      refine ⟨x, hx, hxv, ?_, E, ⟨hE, hEw⟩, hvE, hxE, ?_⟩
      · simpa only [Finset.mem_union, Finset.mem_inter, not_or] using
          (show ¬ (x ∈ A ∧ x ∈ W ∨ x ∈ B) by
            simp only [Finset.mem_union] at hxAB
            tauto)
      · intro u hu
        have huW := hEw (Finset.mem_of_mem_erase hu)
        have := he hu
        simp_all only [Finset.mem_union, Finset.mem_inter]
        tauto
  · rintro ⟨B, hvB, hB, hsafe, hblock⟩
    have hBg : ∀ y ∈ B, TwoSteps bad v y := fun y hy => twoSteps_weakening (hB y hy)
    refine ⟨B, hvB, hBg, (region_safe ha hBg hW).mpr hsafe, ?_⟩
    intro D hD hv
    have hDw := hW D hD (.inl hv)
    obtain ⟨x, hx, hxv, hxAB, E, hE, hvE, hxE, he⟩ := hblock D ⟨hD, hDw⟩ hv
    refine ⟨x, hx, hxv, ?_, E, hE.1, hvE, hxE, ?_⟩
    · have hxW := hDw hx
      simp_all only [Finset.mem_union, Finset.mem_inter]
      tauto
    · intro u hu
      have := he hu
      simp_all only [Finset.mem_union, Finset.mem_inter]
      tauto

/-- Restrict to a region containing all forbidden sets through the candidate
or through a vertex within two overlapping forbidden sets of the candidate. -/
theorem shedding_restrict_region (bad : Finset α → Prop) (A W : Finset α) (v : α)
    (ha : Avoids bad A) (hvW : v ∈ W)
    (hW : ∀ D, bad D → (v ∈ D ∨ ∃ y ∈ D, TwoSteps bad v y) → D ⊆ W) :
    SheddingInLink (Avoids bad) A v ↔
      SheddingInLink (Avoids (fun D => bad D ∧ D ⊆ W)) (A ∩ W) v := by
  rw [shedding_iff_no_blocker, shedding_iff_no_blocker, region_certificate ha hW]
  apply and_congr_left
  intro _
  have hsafe := region_safe (B := ∅) ha (by simp) hW
  simpa only [LinkFace, Finset.disjoint_singleton_right, Finset.mem_inter, hvW, and_true,
    Finset.union_empty, Finset.union_singleton] using and_congr_right (a := v ∉ A) (fun _ => hsafe)

#print axioms shedding_restrict_region

/-- The closed ball in the component of the center. -/
noncomputable def graphBall (G : SimpleGraph α) (v : α) (k : ℕ) : Finset α := by
  classical
  exact Finset.univ.filter (fun w => G.Reachable v w ∧ G.dist v w ≤ k)

private theorem mem_graphBall (G : SimpleGraph α) (v w : α) (k : ℕ) :
    w ∈ graphBall G v k ↔ G.Reachable v w ∧ G.dist v w ≤ k := by
  classical
  simp [graphBall]

/-- The marked ball of radius `3 * r` determines shedding. The local predicate
uses only forbidden connected sets contained in the ball. -/
theorem shedding_restrict_ball (G : SimpleGraph α) (r : ℕ) (A : Finset α) (v : α)
    (hA : RIndependent G r A) :
    SheddingInLink (RIndependent G r) A v ↔
      SheddingInLink (Avoids (fun D => Obstruction G r D ∧ D ⊆ graphBall G v (3 * r)))
        (A ∩ graphBall G v (3 * r)) v := by
  have heq : RIndependent G r = Avoids (Obstruction G r) :=
    funext fun S => propext (rIndependent_iff_avoids G r S)
  rw [heq] at hA ⊢
  apply shedding_restrict_region _ _ _ _ hA
  · exact (mem_graphBall ..).mpr ⟨SimpleGraph.Reachable.refl _, by simp⟩
  · intro D hD ht w hw
    apply (mem_graphBall ..).mpr
    rcases ht with hv | ⟨z, hz, E, F, x, hE, hvE, hxE, hF, hxF, hzF⟩
    · obtain ⟨hr, hd⟩ := connected_finset_distance hD.2 hD.1.le hv hw
      exact ⟨hr, by omega⟩
    · exact three_connected_finsets_distance hE.2 hF.2 hD.2 hE.1.le hF.1.le hD.1.le
        hvE hxE hxF hzF hz hw

#print axioms shedding_restrict_ball

end Locality

/-! ## The marked four-vertex path -/

section Sharpness

private theorem oneIndependent_iff (G : SimpleGraph V) (S : Finset V) :
    RIndependent G 1 S ↔ ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
  classical
  rw [rIndependent_iff_avoids]
  constructor
  · intro h x hx y hy hadj
    have ho : Obstruction G 1 {x, y} := by
      refine ⟨by simp [hadj.ne], ?_⟩
      have hp : (({x, y} : Finset V) : Set V) = {x, y} := by ext u; simp
      rw [hp]
      exact G.induce_pair_connected_of_adj hadj
    exact h {x, y} ho (by intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
  · intro h D ho hDS
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp ho.1
    have hx : x ∈ ({x, y} : Finset V) := by simp
    have hy : y ∈ ({x, y} : Finset V) := by simp
    obtain ⟨hr, hd⟩ := connected_finset_distance ho.2 ho.1.le hx hy
    have hpos : G.dist x y ≠ 0 := fun hz => hxy (hr.dist_eq_zero_iff.mp hz)
    exact h x (hDS hx) y (hDS hy) (SimpleGraph.dist_eq_one_iff_adj.mp (by omega))

/-- On the path of order four, marking the far endpoint changes the shedding
status at zero, although the marked radius-two neighborhoods coincide. -/
theorem path_four_sharpness :
    let G := SimpleGraph.pathGraph 4
    (∅ : Finset (Fin 4)) ∩ graphBall G 0 2 = {3} ∩ graphBall G 0 2 ∧
    ¬ SheddingInLink (RIndependent G 1) ∅ 0 ∧
    SheddingInLink (RIndependent G 1) {3} 0 := by
  dsimp only
  let G := SimpleGraph.pathGraph 4
  have hfar : (3 : Fin 4) ∉ graphBall G 0 2 := by
    intro hz
    obtain ⟨hr, hd⟩ := (mem_graphBall ..).mp hz
    have he : 2 < G.edist 0 3 := by
      apply SimpleGraph.two_lt_edist_iff.mpr
      refine ⟨by decide, ?_, ?_⟩
      · rw [SimpleGraph.pathGraph_adj]
        decide
      · apply Set.eq_empty_iff_forall_notMem.mpr
        intro x
        rw [SimpleGraph.mem_commonNeighbors]
        simp only [G, SimpleGraph.pathGraph_adj]
        omega
    rw [← hr.coe_dist_eq_edist] at he
    exact (not_lt_of_ge hd) (by exact_mod_cast he)
  refine ⟨by ext x; simp; grind, ?_⟩
  let P := fun S : Finset (Fin 4) =>
    ¬ (0 ∈ S ∧ 1 ∈ S) ∧ ¬ (1 ∈ S ∧ 2 ∈ S) ∧ ¬ (2 ∈ S ∧ 3 ∈ S)
  have hP : RIndependent G 1 = P := by
    funext S
    apply propext
    rw [oneIndependent_iff]
    constructor
    · intro h
      refine ⟨fun hz => h 0 hz.1 1 hz.2 ?_, fun hz => h 1 hz.1 2 hz.2 ?_,
        fun hz => h 2 hz.1 3 hz.2 ?_⟩ <;> rw [SimpleGraph.pathGraph_adj] <;> decide
    · intro h x hx y hy hxy
      rw [SimpleGraph.pathGraph_adj] at hxy
      dsimp [P] at h
      fin_cases x <;> fin_cases y <;> simp_all
  change (¬ SheddingInLink (RIndependent G 1) ∅ 0) ∧ SheddingInLink (RIndependent G 1) {3} 0
  rw [hP]
  constructor
  · intro hs
    apply hs.2 {2}
    · constructor
      · simp [LinkFace, P]
      · intro U hu hsub x hx
        have h2 : (2 : Fin 4) ∈ U := hsub (by simp)
        have hi := hu.1.2
        simp only [Finset.empty_union] at hi
        have h0 := hu.2
        dsimp [P] at hi
        fin_cases x <;> simp_all
    · simp [LinkFace, P]
  · constructor
    · simp [LinkFace, P]
    · intro F hF hplus
      have h0 := hF.1.2
      have h3 : (3 : Fin 4) ∉ F := by simpa using hF.1.1.1
      have hi := hplus.2
      simp [P] at hi
      have hEmpty : F = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x
        fin_cases x <;> simp_all
      subst F
      have hvalid : LinkFace P {3} {1} ∧ (0 : Fin 4) ∉ ({1} : Finset _) := by
        simp [LinkFace, P]
      have hsub := hF.2 hvalid (Finset.empty_subset _)
      simp at hsub

#print axioms path_four_sharpness

end Sharpness

end TopologyConjecture2026
