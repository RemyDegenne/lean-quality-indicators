module

public import PaperLib.Combinatorics.GraphConvexity.Accessibility
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Tactic.FinCases

/-!
# Tree Vertex Convexity, Deleted-Vertex Components, and Hull Extreme Points

This module develops *vertex convexity* (connected-induced-subgraph convexity) on `SimpleGraph V`
and proves its convex-geometry properties on trees (`SimpleGraph.IsTree`), connecting
`Mathlib.Combinatorics.SimpleGraph.Acyclic` with
`PaperLib.Combinatorics.GraphConvexity.Accessibility`:

1. **Tree vertex convexity**:
   `SimpleGraph.treeVertexConvexity`, membership characterization, subsingleton/empty/singleton/
   `Set.univ` membership, chain unions, unique-path convexity, nonempty intersections, single-step
   accessibility, `Set.IsConvexityFamily` and `Set.IsAccessibleConvexGeometry` on trees, and
   `Set.IsConvexGeometryFamily` and `Set.HasAntiExchange` on finite trees.
2. **Deleted-vertex components**:
   `SimpleGraph.treeVertexComponent`, convexity and pairwise disjointness of deleted-vertex
   components `Subtype.val '' c.supp` in `G.induce ({w}ᶜ : Set V)`, component containment for
   convex sets avoiding `w`, and `IsTree.deleteVertexComponentEquivNeighbor`.
3. **Hull extreme points**:
   component, pairwise, and neighbor characterizations of `Set.hullExt T.treeVertexConvexity W`,
   leaf membership, coincidence with `Set.convexityExt`, finite Minkowski–Krein–Milman
   reconstruction, and `IsTree.hullExt_treeVertexConvexity_nontrivial`.
4. **Concrete example on `pathGraph 4`**:
   verification on `pathGraph 4` of convex-geometry axioms, `hullExt Set.univ = {0, 3}`,
   `convexityHull {0, 3} = Set.univ`, and `hullExt {0, 2, 3} = {0, 3}`.
-/

public section

namespace SimpleGraph

/-! ### 1. Tree Vertex Convexity Family -/

section TreeVertexConvexity

variable {V : Type*} {G T : SimpleGraph V}

/-- The *vertex convexity* (connected-induced-subgraph convexity) family
`G.treeVertexConvexity : Set (Set V)` of a simple graph `G`, consisting of all vertex subsets `K`
whose induced subgraph `G.induce K` is preconnected.

Defined for an arbitrary `SimpleGraph V` so that induced-subgraph and component lemmas apply
uniformly to general, connected, and acyclic graphs before specializing to trees. -/
def treeVertexConvexity (G : SimpleGraph V) : Set (Set V) :=
  {K : Set V | (G.induce K).Preconnected}

/-- Definitional equality for `SimpleGraph.treeVertexConvexity`. -/
theorem treeVertexConvexity_def (G : SimpleGraph V) :
    G.treeVertexConvexity = {K : Set V | (G.induce K).Preconnected} := by
  rfl

/-- Membership characterization for `SimpleGraph.treeVertexConvexity`. -/
@[simp, grind =]
theorem mem_treeVertexConvexity_iff {K : Set V} :
    K ∈ G.treeVertexConvexity ↔ (G.induce K).Preconnected := by
  rfl

/-- Every subsingleton subset of vertices belongs to `G.treeVertexConvexity`. -/
theorem subsingleton_mem_treeVertexConvexity (G : SimpleGraph V) {K : Set V}
    (hK : K.Subsingleton) : K ∈ G.treeVertexConvexity := by
  rw [mem_treeVertexConvexity_iff]
  have : Subsingleton K := ⟨fun a b ↦ Subtype.ext (hK a.2 b.2)⟩
  exact Preconnected.of_subsingleton

/-- The empty vertex set belongs to `G.treeVertexConvexity`. -/
theorem empty_mem_treeVertexConvexity (G : SimpleGraph V) :
    (∅ : Set V) ∈ G.treeVertexConvexity :=
  G.subsingleton_mem_treeVertexConvexity Set.subsingleton_empty

/-- Every singleton vertex set `{v}` belongs to `G.treeVertexConvexity`. -/
theorem singleton_mem_treeVertexConvexity (G : SimpleGraph V) (v : V) :
    ({v} : Set V) ∈ G.treeVertexConvexity :=
  G.subsingleton_mem_treeVertexConvexity Set.subsingleton_singleton

/-- If `G` is connected, then `Set.univ ∈ G.treeVertexConvexity`. -/
theorem Connected.univ_mem_treeVertexConvexity (hG : G.Connected) :
    Set.univ ∈ G.treeVertexConvexity := by
  rw [mem_treeVertexConvexity_iff]
  exact (induceUnivIso G).preconnected_iff.mpr hG.preconnected

/-- The union of any inclusion chain in `G.treeVertexConvexity` belongs to
`G.treeVertexConvexity`. -/
theorem sUnion_chain_mem_treeVertexConvexity (G : SimpleGraph V) {D : Set (Set V)}
    (hDC : D ⊆ G.treeVertexConvexity) (hch : IsChain (· ⊆ ·) D) :
    ⋃₀ D ∈ G.treeVertexConvexity := by
  rw [mem_treeVertexConvexity_iff]
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨K₁, hK₁D, huK₁⟩ := Set.mem_sUnion.mp hu
  obtain ⟨K₂, hK₂D, hvK₂⟩ := Set.mem_sUnion.mp hv
  rcases hch.total hK₁D hK₂D with h12 | h21
  · have hpre : (G.induce K₂).Preconnected := mem_treeVertexConvexity_iff.mp (hDC hK₂D)
    exact (hpre ⟨u, h12 huK₁⟩ ⟨v, hvK₂⟩).map
      (G.induceHomOfLE (Set.subset_sUnion_of_mem hK₂D)).toHom
  · have hpre : (G.induce K₁).Preconnected := mem_treeVertexConvexity_iff.mp (hDC hK₁D)
    exact (hpre ⟨u, huK₁⟩ ⟨v, h21 hvK₂⟩).map
      (G.induceHomOfLE (Set.subset_sUnion_of_mem hK₁D)).toHom

/-- **Unique-path convexity in acyclic graphs**: if `T` is acyclic and `K ∈ T.treeVertexConvexity`
contains `u` and `v`, then `K` contains every vertex on any simple path `p : T.Walk u v`. -/
theorem IsAcyclic.support_subset_of_mem_treeVertexConvexity (hT : T.IsAcyclic) {K : Set V}
    (hK : K ∈ T.treeVertexConvexity) {u v : V} (hu : u ∈ K) (hv : v ∈ K)
    {p : T.Walk u v} (hp : p.IsPath) : ∀ x ∈ p.support, x ∈ K := by
  obtain ⟨q, hq⟩ := (mem_treeVertexConvexity_iff.mp hK).exists_isPath ⟨u, hu⟩ ⟨v, hv⟩
  have hpq : p = q.map (Embedding.induce K).toHom :=
    Subtype.mk.inj ((hT.subsingleton_path u v).elim ⟨p, hp⟩ ⟨_, hq.map Subtype.val_injective⟩)
  intro x hx
  have hmem : x ∈ (q.map (Embedding.induce K).toHom).support := hpq ▸ hx
  rw [Walk.support_map, List.mem_map] at hmem
  obtain ⟨y, _, rfl⟩ := hmem
  exact y.2

/-- **Unique-path convexity in trees**: if `T` is a tree and `K ∈ T.treeVertexConvexity` contains
`u` and `v`, then `K` contains every vertex on any simple path `p : T.Walk u v`. -/
theorem IsTree.support_subset_of_mem_treeVertexConvexity (hT : T.IsTree) {K : Set V}
    (hK : K ∈ T.treeVertexConvexity) {u v : V} (hu : u ∈ K) (hv : v ∈ K)
    {p : T.Walk u v} (hp : p.IsPath) : ∀ x ∈ p.support, x ∈ K :=
  hT.isAcyclic.support_subset_of_mem_treeVertexConvexity hK hu hv hp

/-- Pathwise characterization of `T.treeVertexConvexity` on a tree `T`. -/
theorem IsTree.mem_treeVertexConvexity_iff_path_support (hT : T.IsTree) {K : Set V} :
    K ∈ T.treeVertexConvexity ↔
      ∀ ⦃u v : V⦄, u ∈ K → v ∈ K → ∀ ⦃p : T.Walk u v⦄, p.IsPath → ∀ x ∈ p.support, x ∈ K := by
  refine ⟨fun hK u v hu hv p hp ↦ hT.support_subset_of_mem_treeVertexConvexity hK hu hv hp,
    fun h ↦ mem_treeVertexConvexity_iff.mpr fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u v
  exact ⟨p.induce K (h hu hv hp)⟩

/-- In an acyclic graph `T`, `T.treeVertexConvexity` is closed under intersections of nonempty
subfamilies `D ⊆ T.treeVertexConvexity`. -/
theorem IsAcyclic.sInter_nonempty_mem_treeVertexConvexity (hT : T.IsAcyclic) {D : Set (Set V)}
    (hD : D.Nonempty) (hDC : D ⊆ T.treeVertexConvexity) :
    ⋂₀ D ∈ T.treeVertexConvexity := by
  rw [mem_treeVertexConvexity_iff]
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨K₀, hK₀D⟩ := hD
  obtain ⟨q, hq⟩ :=
    (mem_treeVertexConvexity_iff.mp (hDC hK₀D)).exists_isPath ⟨u, hu K₀ hK₀D⟩ ⟨v, hv K₀ hK₀D⟩
  let p : T.Walk u v := q.map (Embedding.induce K₀).toHom
  have hp : p.IsPath := hq.map Subtype.val_injective
  exact ⟨p.induce (⋂₀ D) fun x hx K hKD ↦
    hT.support_subset_of_mem_treeVertexConvexity (hDC hKD) (hu K hKD) (hv K hKD) hp x hx⟩

/-- In a tree `T`, `T.treeVertexConvexity` is closed under binary intersections. -/
theorem IsTree.inter_mem_treeVertexConvexity (hT : T.IsTree) {K L : Set V}
    (hK : K ∈ T.treeVertexConvexity) (hL : L ∈ T.treeVertexConvexity) :
    K ∩ L ∈ T.treeVertexConvexity := by
  rw [← Set.sInter_pair]
  exact hT.isAcyclic.sInter_nonempty_mem_treeVertexConvexity (Set.insert_nonempty K {L})
    (Set.pair_subset hK hL)

/-- Single-step accessibility for `G.treeVertexConvexity` in any connected graph `G`. -/
theorem Connected.exists_insert_mem_treeVertexConvexity (hG : G.Connected) {K : Set V}
    (hK : K ∈ G.treeVertexConvexity) (hKne : K ≠ Set.univ) :
    ∃ a ∉ K, insert a K ∈ G.treeVertexConvexity := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨u, huK⟩
  · obtain ⟨a⟩ := hG.nonempty
    exact ⟨a, Set.notMem_empty a, by simp [G.singleton_mem_treeVertexConvexity a]⟩
  · obtain ⟨v, hvK⟩ := Set.ne_univ_iff_exists_notMem K |>.mp hKne
    obtain ⟨p⟩ := hG u v
    obtain ⟨d, _, hd_fst, hd_snd⟩ := p.exists_boundary_dart K huK hvK
    refine ⟨d.snd, hd_snd, mem_treeVertexConvexity_iff.mpr ?_⟩
    have hsub : K ⊆ insert d.snd K := Set.subset_insert d.snd K
    have hadj : (G.induce (insert d.snd K)).Adj ⟨d.snd, Set.mem_insert d.snd K⟩
        ⟨d.fst, hsub hd_fst⟩ := d.adj.symm
    have hreachK : ∀ ⦃x y : V⦄ (hx : x ∈ K) (hy : y ∈ K),
        (G.induce (insert d.snd K)).Reachable ⟨x, hsub hx⟩ ⟨y, hsub hy⟩ := fun x y hx hy ↦
      ((mem_treeVertexConvexity_iff.mp hK) ⟨x, hx⟩ ⟨y, hy⟩).map (G.induceHomOfLE hsub).toHom
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxK <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hyK
    · exact Reachable.rfl
    · exact hadj.reachable.trans (hreachK hd_fst hyK)
    · exact (hreachK hxK hd_fst).trans hadj.symm.reachable
    · exact hreachK hxK hyK

/-- Single-step accessibility for `T.treeVertexConvexity` in any tree `T`. -/
theorem IsTree.exists_insert_mem_treeVertexConvexity (hT : T.IsTree) {K : Set V}
    (hK : K ∈ T.treeVertexConvexity) (hKne : K ≠ Set.univ) :
    ∃ a ∉ K, insert a K ∈ T.treeVertexConvexity :=
  hT.connected.exists_insert_mem_treeVertexConvexity hK hKne

/-- For every tree `T`, `T.treeVertexConvexity` is an abstract convexity family
(`Set.IsConvexityFamily`). -/
theorem IsTree.isConvexityFamily_treeVertexConvexity (hT : T.IsTree) :
    Set.IsConvexityFamily T.treeVertexConvexity :=
  Set.isConvexityFamily_iff.mpr
    ⟨empty_mem_treeVertexConvexity T, hT.connected.univ_mem_treeVertexConvexity,
      fun _ hD hDC ↦ hT.isAcyclic.sInter_nonempty_mem_treeVertexConvexity hD hDC,
      fun _ _ hDC hch ↦ T.sUnion_chain_mem_treeVertexConvexity hDC hch⟩

/-- For every tree `T`, `T.treeVertexConvexity` is an accessible convex geometry
(`Set.IsAccessibleConvexGeometry`). -/
theorem IsTree.isAccessibleConvexGeometry_treeVertexConvexity (hT : T.IsTree) :
    Set.IsAccessibleConvexGeometry T.treeVertexConvexity :=
  Set.isAccessibleConvexGeometry_iff.mpr
    ⟨hT.connected.univ_mem_treeVertexConvexity,
      fun _ hD hDC ↦ hT.isAcyclic.sInter_nonempty_mem_treeVertexConvexity hD hDC,
      fun _ hK hKne ↦ hT.exists_insert_mem_treeVertexConvexity hK hKne⟩

/-- For every finite tree `T`, `T.treeVertexConvexity` is a convex geometry
(`Set.IsConvexGeometryFamily`). -/
theorem IsTree.isConvexGeometryFamily_treeVertexConvexity [Finite V] (hT : T.IsTree) :
    Set.IsConvexGeometryFamily T.treeVertexConvexity :=
  Set.isAccessibleConvexGeometry_and_empty_iff_isConvexGeometryFamily.mp
    ⟨hT.isAccessibleConvexGeometry_treeVertexConvexity, empty_mem_treeVertexConvexity T⟩

/-- For every finite tree `T`, `T.treeVertexConvexity` satisfies the anti-exchange property
(`Set.HasAntiExchange`). -/
theorem IsTree.hasAntiExchange_treeVertexConvexity [Finite V] (hT : T.IsTree) :
    Set.HasAntiExchange T.treeVertexConvexity :=
  hT.isAccessibleConvexGeometry_treeVertexConvexity.hasAntiExchange

end TreeVertexConvexity

/-! ### 2. Deleted-Vertex Component Decomposition -/

section DeletedVertexComponents

variable {V : Type*} {G T : SimpleGraph V}

/-- The connected component of `v` in `G.induce ({w}ᶜ : Set V)`, viewed as a subset of `V`
(returning `∅` when `v = w`).

Defined for an arbitrary `SimpleGraph V` so that convexity and separation properties hold prior
to invoking the tree-specific neighbor bijection `IsTree.deleteVertexComponentEquivNeighbor`. -/
def treeVertexComponent (G : SimpleGraph V) (w v : V) : Set V :=
  {u : V | ∃ (hu : u ≠ w) (hv : v ≠ w), (G.induce ({w}ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩}

/-- Definitional equality for `SimpleGraph.treeVertexComponent`. -/
theorem treeVertexComponent_def (G : SimpleGraph V) (w v : V) :
    G.treeVertexComponent w v =
      {u : V | ∃ (hu : u ≠ w) (hv : v ≠ w),
        (G.induce ({w}ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩} := by
  rfl

/-- Membership characterization for `SimpleGraph.treeVertexComponent`. -/
theorem mem_treeVertexComponent_iff {w v u : V} :
    u ∈ G.treeVertexComponent w v ↔
      ∃ (hu : u ≠ w) (hv : v ≠ w), (G.induce ({w}ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  rfl

/-- Deleting `w` yields the empty component at `v = w`. -/
@[simp]
theorem treeVertexComponent_self (G : SimpleGraph V) (w : V) :
    G.treeVertexComponent w w = ∅ := by
  ext u
  simp [mem_treeVertexComponent_iff]

/-- Symmetry of reachability in `G.induce ({w}ᶜ : Set V)` expressed on `treeVertexComponent`. -/
theorem treeVertexComponent_comm (G : SimpleGraph V) (w u v : V) :
    u ∈ G.treeVertexComponent w v ↔ v ∈ G.treeVertexComponent w u := by
  simp only [mem_treeVertexComponent_iff]
  exact ⟨fun ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩, fun ⟨hv, hu, h⟩ ↦ ⟨hu, hv, h.symm⟩⟩

/-- For `hv : v ≠ w`, `Subtype.val '' (mk ⟨v, hv⟩).supp` coincides with
`G.treeVertexComponent w v`. -/
theorem image_val_supp_eq_treeVertexComponent (G : SimpleGraph V) (w : V) {v : V} (hv : v ≠ w) :
    Subtype.val '' ((G.induce ({w}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩).supp =
      G.treeVertexComponent w v := by
  ext u
  simp only [Set.mem_image, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
    Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff, exists_and_right,
    exists_eq_right, mem_treeVertexComponent_iff]
  exact ⟨fun ⟨hu, h⟩ ↦ ⟨hu, hv, h⟩, fun ⟨hu, _, h⟩ ↦ ⟨hu, h⟩⟩

/-- The vertex-set image `Subtype.val '' c.supp` of every connected component `c` of
`G.induce ({w}ᶜ : Set V)` belongs to `G.treeVertexConvexity`. -/
theorem image_val_supp_mem_treeVertexConvexity (G : SimpleGraph V) (w : V)
    (c : (G.induce ({w}ᶜ : Set V)).ConnectedComponent) :
    Subtype.val '' c.supp ∈ G.treeVertexConvexity := by
  rw [mem_treeVertexConvexity_iff]
  rintro ⟨u, x, hx, rfl⟩ ⟨v, y, hy, rfl⟩
  let φ : c.toSimpleGraph →g G.induce (Subtype.val '' c.supp) :=
    { toFun := fun z ↦ ⟨z.1.1, z.1, z.2, rfl⟩
      map_rel' := fun hadj ↦ hadj }
  exact (c.connected_toSimpleGraph ⟨x, hx⟩ ⟨y, hy⟩).map φ

/-- Every deleted-vertex component `G.treeVertexComponent w v` belongs to
`G.treeVertexConvexity`. -/
theorem treeVertexComponent_mem_treeVertexConvexity (G : SimpleGraph V) (w v : V) :
    G.treeVertexComponent w v ∈ G.treeVertexConvexity := by
  by_cases hv : v = w
  · subst hv
    rw [treeVertexComponent_self]
    exact G.empty_mem_treeVertexConvexity
  · rw [← G.image_val_supp_eq_treeVertexComponent w hv]
    exact G.image_val_supp_mem_treeVertexConvexity w _

/-- The deleted vertex `w` does not lie in `Subtype.val '' c.supp` for any component `c`. -/
theorem notMem_image_val_supp (G : SimpleGraph V) (w : V)
    (c : (G.induce ({w}ᶜ : Set V)).ConnectedComponent) :
    w ∉ Subtype.val '' c.supp := by
  rintro ⟨x, _, hxw⟩
  exact x.2 hxw

/-- Distinct connected components of `G.induce ({w}ᶜ : Set V)` have pairwise disjoint vertex
images in `V`. -/
theorem pairwise_disjoint_image_val_supp (G : SimpleGraph V) (w : V) :
    Pairwise fun c₁ c₂ : (G.induce ({w}ᶜ : Set V)).ConnectedComponent ↦
      Disjoint (Subtype.val '' c₁.supp) (Subtype.val '' c₂.supp) :=
  fun _ _ hne ↦ Set.disjoint_image_iff Subtype.val_injective |>.mpr
    ((G.induce ({w}ᶜ : Set V)).pairwise_disjoint_supp_connectedComponent hne)

/-- Every convex set `K ∈ G.treeVertexConvexity` avoiding `w` is either empty or contained in
`Subtype.val '' c.supp` for a single connected component `c` of `G.induce ({w}ᶜ : Set V)`. -/
theorem eq_empty_or_subset_image_val_supp_of_notMem (G : SimpleGraph V) {w : V} {K : Set V}
    (hK : K ∈ G.treeVertexConvexity) (hwK : w ∉ K) :
    K = ∅ ∨ ∃ c : (G.induce ({w}ᶜ : Set V)).ConnectedComponent, K ⊆ Subtype.val '' c.supp := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨u, huK⟩
  · exact Or.inl rfl
  · have huw : u ≠ w := fun h ↦ hwK (h ▸ huK)
    refine Or.inr ⟨(G.induce ({w}ᶜ : Set V)).connectedComponentMk ⟨u, huw⟩, fun v hvK ↦ ?_⟩
    have hvw : v ≠ w := fun h ↦ hwK (h ▸ hvK)
    have hKsub : K ⊆ ({w}ᶜ : Set V) := Set.subset_compl_singleton_iff.mpr hwK
    have hreach : (G.induce ({w}ᶜ : Set V)).Reachable ⟨v, hvw⟩ ⟨u, huw⟩ :=
      ((mem_treeVertexConvexity_iff.mp hK) ⟨v, hvK⟩ ⟨u, huK⟩).map (G.induceHomOfLE hKsub).toHom
    exact ⟨⟨v, hvw⟩, ConnectedComponent.eq.mpr hreach, rfl⟩

private lemma eq_of_adj_reachable_induce_compl (hT : T.IsAcyclic) {w v₁ v₂ : V}
    (h₁ : T.Adj w v₁) (h₂ : T.Adj w v₂)
    (hr : (T.induce ({w}ᶜ : Set V)).Reachable ⟨v₁, h₁.ne.symm⟩ ⟨v₂, h₂.ne.symm⟩) :
    v₁ = v₂ := by
  obtain ⟨r, hrp⟩ := hr.exists_isPath
  have hw_notMem : w ∉ (r.map (Embedding.induce ({w}ᶜ : Set V)).toHom).support := by
    rw [Walk.support_map, List.mem_map]
    rintro ⟨y, _, hy⟩
    exact y.2 hy
  let r' : T.Walk v₁ v₂ := r.map (Embedding.induce ({w}ᶜ : Set V)).toHom
  have hcons : (Walk.cons h₁ r').IsPath :=
    (Walk.cons_isPath_iff h₁ r').mpr ⟨hrp.map Subtype.val_injective, hw_notMem⟩
  have hwalk : Walk.cons h₁ r' = h₂.toWalk :=
    Subtype.mk.inj ((hT.subsingleton_path w v₂).elim ⟨_, hcons⟩ ⟨_, h₂.isPath_toWalk⟩)
  simpa using congrArg Walk.snd hwalk

private noncomputable def neighborOfCompl (hT : T.IsTree) (w : V) (u : ({w}ᶜ : Set V)) :
    {v : V // T.Adj w v} :=
  let p := Classical.choose (hT.connected.exists_isPath w u.1)
  ⟨p.snd, p.adj_snd (Walk.not_nil_of_ne (Ne.symm u.2))⟩

private lemma neighborOfCompl_reachable (hT : T.IsTree) (w : V) (u : ({w}ᶜ : Set V)) :
    (T.induce ({w}ᶜ : Set V)).Reachable
      ⟨(neighborOfCompl hT w u).1, (neighborOfCompl hT w u).2.ne.symm⟩ u := by
  dsimp only [neighborOfCompl]
  set p := Classical.choose (hT.connected.exists_isPath w u.1)
  have hp : p.IsPath := Classical.choose_spec (hT.connected.exists_isPath w u.1)
  have hw_tail : w ∉ p.tail.support := by
    have hnodup := hp.support_nodup
    rw [← p.cons_tail_eq (Walk.not_nil_of_ne (Ne.symm u.2)), Walk.support_cons,
      List.nodup_cons] at hnodup
    exact hnodup.1
  exact ⟨p.tail.induce ({w}ᶜ : Set V) fun x hx hxw ↦ hw_tail (hxw ▸ hx)⟩

/-- In a tree `T`, deleting a vertex `w` establishes a bijection between the neighbors of `w` in
`T` and the connected components of `T.induce ({w}ᶜ : Set V)`. -/
noncomputable def IsTree.deleteVertexComponentEquivNeighbor (hT : T.IsTree) (w : V) :
    {v : V // T.Adj w v} ≃ (T.induce ({w}ᶜ : Set V)).ConnectedComponent where
  toFun v := (T.induce ({w}ᶜ : Set V)).connectedComponentMk ⟨v.1, v.2.ne.symm⟩
  invFun := ConnectedComponent.lift (neighborOfCompl hT w) fun u₁ u₂ p _ ↦ Subtype.ext <|
    eq_of_adj_reachable_induce_compl hT.isAcyclic
      (neighborOfCompl hT w u₁).2 (neighborOfCompl hT w u₂).2
      (((neighborOfCompl_reachable hT w u₁).trans ⟨p⟩).trans
        (neighborOfCompl_reachable hT w u₂).symm)
  left_inv v := Subtype.ext <| eq_of_adj_reachable_induce_compl hT.isAcyclic
    (neighborOfCompl hT w ⟨v.1, v.2.ne.symm⟩).2 v.2
    (neighborOfCompl_reachable hT w ⟨v.1, v.2.ne.symm⟩)
  right_inv c := c.ind fun u ↦ ConnectedComponent.eq.mpr (neighborOfCompl_reachable hT w u)

/-- Evaluation of `IsTree.deleteVertexComponentEquivNeighbor` on a neighbor `v` of `w`. -/
@[simp]
theorem IsTree.deleteVertexComponentEquivNeighbor_apply (hT : T.IsTree) (w : V)
    (v : {v : V // T.Adj w v}) :
    hT.deleteVertexComponentEquivNeighbor w v =
      (T.induce ({w}ᶜ : Set V)).connectedComponentMk ⟨v.1, v.2.ne.symm⟩ := by
  rfl

/-- The unique neighbor selected by `(hT.deleteVertexComponentEquivNeighbor w).symm c` belongs
to `Subtype.val '' c.supp`. -/
theorem IsTree.mem_image_val_supp_deleteVertexComponentEquivNeighbor_symm (hT : T.IsTree) (w : V)
    (c : (T.induce ({w}ᶜ : Set V)).ConnectedComponent) :
    ((hT.deleteVertexComponentEquivNeighbor w).symm c).1 ∈ Subtype.val '' c.supp := by
  have hmk := (hT.deleteVertexComponentEquivNeighbor w).apply_symm_apply c
  rw [IsTree.deleteVertexComponentEquivNeighbor_apply] at hmk
  exact ⟨⟨_, _⟩, hmk, rfl⟩

/-- Every component support image `Subtype.val '' c.supp` in `T.induce ({w}ᶜ : Set V)` equals
`T.treeVertexComponent w v` for `v = (hT.deleteVertexComponentEquivNeighbor w).symm c`. -/
theorem IsTree.image_val_supp_eq_treeVertexComponent_symm (hT : T.IsTree) (w : V)
    (c : (T.induce ({w}ᶜ : Set V)).ConnectedComponent) :
    Subtype.val '' c.supp =
      T.treeVertexComponent w ((hT.deleteVertexComponentEquivNeighbor w).symm c).1 := by
  have hmk := (hT.deleteVertexComponentEquivNeighbor w).apply_symm_apply c
  rw [IsTree.deleteVertexComponentEquivNeighbor_apply] at hmk
  rw [← T.image_val_supp_eq_treeVertexComponent w
    ((hT.deleteVertexComponentEquivNeighbor w).symm c).2.ne.symm, hmk]

/-- A neighbor `v` of `w` corresponds to component `c` under `deleteVertexComponentEquivNeighbor`
if and only if `v.1 ∈ Subtype.val '' c.supp`. -/
theorem IsTree.deleteVertexComponentEquivNeighbor_symm_eq_iff (hT : T.IsTree) (w : V)
    (c : (T.induce ({w}ᶜ : Set V)).ConnectedComponent) (v : {v : V // T.Adj w v}) :
    (hT.deleteVertexComponentEquivNeighbor w).symm c = v ↔ v.1 ∈ Subtype.val '' c.supp := by
  rw [Equiv.symm_apply_eq, IsTree.deleteVertexComponentEquivNeighbor_apply]
  refine ⟨fun h ↦ ⟨⟨v.1, v.2.ne.symm⟩, h.symm, rfl⟩, ?_⟩
  rintro ⟨⟨u, hu⟩, huc, rfl⟩
  exact huc.symm

end DeletedVertexComponents

/-! ### 3. Hull Extreme Points of Tree Vertex Convexity -/

section TreeHullExt

variable {V : Type*} {G T : SimpleGraph V}

/-- Characterization of `Set.hullExt G.treeVertexConvexity W`: a vertex `w` is a hull extreme
point of `W` iff `w ∈ W` and `W \ {w}` is empty or contained in one connected component of
`G.induce ({w}ᶜ : Set V)`. -/
theorem mem_hullExt_treeVertexConvexity_iff (G : SimpleGraph V) (W : Set V) (w : V) :
    w ∈ Set.hullExt G.treeVertexConvexity W ↔
      w ∈ W ∧ (W \ {w} = ∅ ∨
        ∃ c : (G.induce ({w}ᶜ : Set V)).ConnectedComponent, W \ {w} ⊆ Subtype.val '' c.supp) := by
  rw [Set.mem_hullExt_iff, Set.mem_convexityHull_iff]
  push Not
  refine and_congr_right fun _ ↦ ⟨fun ⟨K, hK, hWK, hwK⟩ ↦ ?_, ?_⟩
  · rcases G.eq_empty_or_subset_image_val_supp_of_notMem hK hwK with rfl | ⟨c, hc⟩
    · exact Or.inl (Set.eq_empty_of_subset hWK rfl)
    · exact Or.inr ⟨c, hWK.trans hc⟩
  · rintro (hEmpty | ⟨c, hc⟩)
    · exact ⟨∅, empty_mem_treeVertexConvexity G, hEmpty.subset, Set.notMem_empty w⟩
    · exact ⟨Subtype.val '' c.supp, G.image_val_supp_mem_treeVertexConvexity w c, hc,
        G.notMem_image_val_supp w c⟩

/-- Pairwise reachability characterization of `Set.hullExt G.treeVertexConvexity W`: `w` is a
hull extreme point of `W` iff `w ∈ W` and every pair of vertices in `W \ {w}` is reachable in
`G.induce ({w}ᶜ : Set V)`. -/
theorem mem_hullExt_treeVertexConvexity_iff_pairwise (G : SimpleGraph V) (W : Set V) (w : V) :
    w ∈ Set.hullExt G.treeVertexConvexity W ↔
      w ∈ W ∧ ∀ ⦃u : V⦄ (hu : u ∈ W \ {w}) ⦃v : V⦄ (hv : v ∈ W \ {w}),
        (G.induce ({w}ᶜ : Set V)).Reachable ⟨u, hu.2⟩ ⟨v, hv.2⟩ := by
  rw [G.mem_hullExt_treeVertexConvexity_iff W w]
  refine and_congr_right fun _ ↦ ⟨?_, fun hpair ↦ ?_⟩
  · rintro (hEmpty | ⟨c, hc⟩) u hu v hv
    · simp [hEmpty] at hu
    · obtain ⟨⟨u', hu'⟩, hu'c, rfl⟩ := hc hu
      obtain ⟨⟨v', hv'⟩, hv'c, rfl⟩ := hc hv
      exact c.reachable_of_mem_supp hu'c hv'c
  · rcases (W \ {w}).eq_empty_or_nonempty with hEmpty | ⟨u₀, hu₀⟩
    · exact Or.inl hEmpty
    · exact Or.inr ⟨(G.induce ({w}ᶜ : Set V)).connectedComponentMk ⟨u₀, hu₀.2⟩, fun v hv ↦
        ⟨⟨v, hv.2⟩, ConnectedComponent.eq.mpr (hpair hv hu₀), rfl⟩⟩

/-- Characterization of `Set.hullExt G.treeVertexConvexity W` via
`SimpleGraph.treeVertexComponent`. -/
theorem mem_hullExt_treeVertexConvexity_iff_forall_mem_treeVertexComponent (G : SimpleGraph V)
    (W : Set V) (w : V) :
    w ∈ Set.hullExt G.treeVertexConvexity W ↔
      w ∈ W ∧ ∀ u ∈ W \ {w}, ∀ v ∈ W \ {w}, u ∈ G.treeVertexComponent w v := by
  rw [G.mem_hullExt_treeVertexConvexity_iff_pairwise W w]
  refine and_congr_right fun _ ↦ ⟨fun h u hu v hv ↦ ⟨hu.2, hv.2, h hu hv⟩, ?_⟩
  rintro h u hu v hv
  obtain ⟨_, _, hr⟩ := h u hu v hv
  exact hr

/-- Neighbor-component characterization of `Set.hullExt T.treeVertexConvexity W` in a tree `T`. -/
theorem IsTree.mem_hullExt_treeVertexConvexity_iff_exists_adj (hT : T.IsTree) (W : Set V)
    (w : V) :
    w ∈ Set.hullExt T.treeVertexConvexity W ↔
      w ∈ W ∧ (W \ {w} = ∅ ∨ ∃ v : V, T.Adj w v ∧ W \ {w} ⊆ T.treeVertexComponent w v) := by
  rw [T.mem_hullExt_treeVertexConvexity_iff W w]
  refine and_congr_right fun _ ↦ or_congr_right ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨v, hadj, hv⟩ ↦ ?_⟩
  · refine ⟨((hT.deleteVertexComponentEquivNeighbor w).symm c).1,
      ((hT.deleteVertexComponentEquivNeighbor w).symm c).2, ?_⟩
    rwa [← hT.image_val_supp_eq_treeVertexComponent_symm w c]
  · refine ⟨(T.induce ({w}ᶜ : Set V)).connectedComponentMk ⟨v, hadj.ne.symm⟩, ?_⟩
    rwa [T.image_val_supp_eq_treeVertexComponent w hadj.ne.symm]

/-- Unique-neighbor characterization of `Set.hullExt T.treeVertexConvexity W` when `W \ {w}` is
nonempty. -/
theorem IsTree.mem_hullExt_treeVertexConvexity_iff_existsUnique_adj (hT : T.IsTree) {W : Set V}
    {w : V} (hne : (W \ {w}).Nonempty) :
    w ∈ Set.hullExt T.treeVertexConvexity W ↔
      w ∈ W ∧ ∃! v : V, T.Adj w v ∧ W \ {w} ⊆ T.treeVertexComponent w v := by
  rw [hT.mem_hullExt_treeVertexConvexity_iff_exists_adj W w]
  refine and_congr_right fun _ ↦ ?_
  rw [or_iff_right (Set.nonempty_iff_ne_empty.mp hne)]
  refine ⟨fun ⟨v, hadj, hv⟩ ↦ ⟨v, ⟨hadj, hv⟩, fun v' ⟨hadj', hv'⟩ ↦ ?_⟩,
    fun ⟨v, hv, _⟩ ↦ ⟨v, hv⟩⟩
  obtain ⟨u, hu⟩ := hne
  obtain ⟨_, _, hr1⟩ := mem_treeVertexComponent_iff.mp (hv hu)
  obtain ⟨_, _, hr2⟩ := mem_treeVertexComponent_iff.mp (hv' hu)
  exact eq_of_adj_reachable_induce_compl hT.isAcyclic hadj' hadj (hr2.symm.trans hr1)

/-- Deleting a vertex `w` with at most one neighbor in a tree `T` leaves a preconnected induced
subgraph `T.induce ({w}ᶜ : Set V)`. -/
theorem IsTree.preconnected_induce_compl_of_subsingleton_neighborSet (hT : T.IsTree) {w : V}
    (hw : (T.neighborSet w).Subsingleton) : (T.induce ({w}ᶜ : Set V)).Preconnected := by
  rw [← subsingleton_connectedComponent_iff]
  have : Subsingleton {v : V // T.Adj w v} := ⟨fun a b ↦ Subtype.ext (hw a.2 b.2)⟩
  exact (hT.deleteVertexComponentEquivNeighbor w).symm.subsingleton

/-- Every leaf (or isolated vertex) `w ∈ W` of a tree `T` is a hull extreme point of `W`. -/
theorem IsTree.mem_hullExt_treeVertexConvexity_of_subsingleton_neighborSet (hT : T.IsTree)
    {W : Set V} {w : V} (hwW : w ∈ W) (hw : (T.neighborSet w).Subsingleton) :
    w ∈ Set.hullExt T.treeVertexConvexity W :=
  (T.mem_hullExt_treeVertexConvexity_iff_pairwise W w).mpr
    ⟨hwW, fun u hu v hv ↦ hT.preconnected_induce_compl_of_subsingleton_neighborSet hw
      ⟨u, hu.2⟩ ⟨v, hv.2⟩⟩

/-- On any convex set `K ∈ T.treeVertexConvexity` of a tree `T`, hull extreme points coincide with
deletion extreme points `K \ {w} ∈ T.treeVertexConvexity`. -/
theorem IsTree.mem_hullExt_treeVertexConvexity_iff_sdiff_mem (hT : T.IsTree) {K : Set V}
    (hK : K ∈ T.treeVertexConvexity) {w : V} :
    w ∈ Set.hullExt T.treeVertexConvexity K ↔ w ∈ K ∧ K \ {w} ∈ T.treeVertexConvexity :=
  hT.isAccessibleConvexGeometry_treeVertexConvexity.mem_hullExt_iff_sdiff_mem hK

/-- On any convex set `K ∈ T.treeVertexConvexity` of a tree `T`, `Set.hullExt` coincides with
`Set.convexityExt`. -/
theorem IsTree.hullExt_treeVertexConvexity_eq_convexityExt (hT : T.IsTree) {K : Set V}
    (hK : K ∈ T.treeVertexConvexity) :
    Set.hullExt T.treeVertexConvexity K = Set.convexityExt T.treeVertexConvexity K :=
  hT.isAccessibleConvexGeometry_treeVertexConvexity.hullExt_eq_convexityExt hK

/-- Minkowski–Krein–Milman hull reconstruction for `T.treeVertexConvexity` on a finite tree. -/
theorem IsTree.convexityHull_hullExt_treeVertexConvexity [Finite V] (hT : T.IsTree) (W : Set V) :
    Set.convexityHull T.treeVertexConvexity (Set.hullExt T.treeVertexConvexity W) =
      Set.convexityHull T.treeVertexConvexity W :=
  hT.isAccessibleConvexGeometry_treeVertexConvexity.convexityHull_hullExt W

/-- Minkowski–Krein–Milman reconstruction for closed sets `K ∈ T.treeVertexConvexity` on a finite
tree `T`. -/
theorem IsTree.convexityHull_hullExt_treeVertexConvexity_mem [Finite V] (hT : T.IsTree)
    {K : Set V} (hK : K ∈ T.treeVertexConvexity) :
    Set.convexityHull T.treeVertexConvexity (Set.hullExt T.treeVertexConvexity K) = K :=
  hT.isAccessibleConvexGeometry_treeVertexConvexity.convexityHull_hullExt_mem hK

/-- **Extreme-point nontriviality on finite trees**: for every finite tree `T` and every
nontrivial vertex subset `W : Set V`, `Set.hullExt T.treeVertexConvexity W` is nontrivial. -/
theorem IsTree.hullExt_treeVertexConvexity_nontrivial [Finite V] (hT : T.IsTree) {W : Set V}
    (hW : W.Nontrivial) : (Set.hullExt T.treeVertexConvexity W).Nontrivial := by
  by_contra hnot
  have hsub : (Set.hullExt T.treeVertexConvexity W).Subsingleton := fun x hx y hy ↦ by
    by_contra hne
    exact hnot ⟨x, hx, y, hy, hne⟩
  have hE : Set.hullExt T.treeVertexConvexity W ∈ T.treeVertexConvexity :=
    T.subsingleton_mem_treeVertexConvexity hsub
  have hWsub : W ⊆ Set.hullExt T.treeVertexConvexity W := by
    calc
      W ⊆ Set.convexityHull T.treeVertexConvexity W :=
        Set.subset_convexityHull T.treeVertexConvexity W
      _ = Set.convexityHull T.treeVertexConvexity (Set.hullExt T.treeVertexConvexity W) :=
        (hT.convexityHull_hullExt_treeVertexConvexity W).symm
      _ = Set.hullExt T.treeVertexConvexity W := Set.convexityHull_eq_self hE
  obtain ⟨x, hx, y, hy, hxy⟩ := hW
  exact hxy (hsub (hWsub hx) (hWsub hy))

end TreeHullExt

/-! ### 4. Concrete Example on `pathGraph 4` -/

section Examples

private lemma isTree_pathGraph_four : (pathGraph 4).IsTree := by simp

/-- `(pathGraph 4).treeVertexConvexity` is an abstract convexity family on `Fin 4`. -/
theorem isConvexityFamily_treeVertexConvexity_pathGraph_four :
    Set.IsConvexityFamily (pathGraph 4).treeVertexConvexity :=
  isTree_pathGraph_four.isConvexityFamily_treeVertexConvexity

/-- `(pathGraph 4).treeVertexConvexity` is an accessible convex geometry on `Fin 4`. -/
theorem isAccessibleConvexGeometry_treeVertexConvexity_pathGraph_four :
    Set.IsAccessibleConvexGeometry (pathGraph 4).treeVertexConvexity :=
  isTree_pathGraph_four.isAccessibleConvexGeometry_treeVertexConvexity

/-- `(pathGraph 4).treeVertexConvexity` is a convex geometry on `Fin 4`. -/
theorem isConvexGeometryFamily_treeVertexConvexity_pathGraph_four :
    Set.IsConvexGeometryFamily (pathGraph 4).treeVertexConvexity :=
  isTree_pathGraph_four.isConvexGeometryFamily_treeVertexConvexity

/-- `(pathGraph 4).treeVertexConvexity` satisfies the anti-exchange property on `Fin 4`. -/
theorem hasAntiExchange_treeVertexConvexity_pathGraph_four :
    Set.HasAntiExchange (pathGraph 4).treeVertexConvexity :=
  isTree_pathGraph_four.hasAntiExchange_treeVertexConvexity

private lemma not_reachable_induce_compl_of_lt_lt (a b c : Fin 4) (hab : a ≤ b) (hbc : b ≤ c)
    (ha : a ≠ b) (hc : c ≠ b) :
    ¬ ((pathGraph 4).induce ({b}ᶜ : Set (Fin 4))).Reachable ⟨a, ha⟩ ⟨c, hc⟩ := by
  rintro ⟨p⟩
  have hb : b ∈ (p.map (Embedding.induce ({b}ᶜ : Set (Fin 4))).toHom).support :=
    Walk.mem_support_hasse_of_ge_of_le (Fin 4)
      (show (hasse (Fin 4)).Walk a c from p.map (Embedding.induce ({b}ᶜ : Set (Fin 4))).toHom)
      hab hbc
  rw [Walk.support_map, List.mem_map] at hb
  obtain ⟨y, _, hy⟩ := hb
  exact y.2 hy

/-- The non-contiguous pair `{0, 2}` is not vertex-convex in `pathGraph 4`. -/
theorem pair_zero_two_notMem_treeVertexConvexity_pathGraph_four :
    ({0, 2} : Set (Fin 4)) ∉ (pathGraph 4).treeVertexConvexity := by
  rw [mem_treeVertexConvexity_iff]
  intro hpre
  obtain ⟨p⟩ := hpre ⟨0, by simp⟩ ⟨2, by simp⟩
  have h1 : (1 : Fin 4) ∈ (p.map (Embedding.induce ({0, 2} : Set (Fin 4))).toHom).support :=
    Walk.mem_support_hasse_of_ge_of_le (Fin 4)
      (show (hasse (Fin 4)).Walk 0 2 from p.map (Embedding.induce ({0, 2} : Set (Fin 4))).toHom)
      (by decide) (by decide)
  rw [Walk.support_map, List.mem_map] at h1
  obtain ⟨y, _, hy⟩ := h1
  have hy1 : y.1 = 1 := hy
  have hy2 := y.2
  rw [hy1] at hy2
  simp at hy2

/-- The adjacent pair `{1, 2}` is vertex-convex in `pathGraph 4`. -/
theorem pair_one_two_mem_treeVertexConvexity_pathGraph_four :
    ({1, 2} : Set (Fin 4)) ∈ (pathGraph 4).treeVertexConvexity := by
  rw [mem_treeVertexConvexity_iff]
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have hadj : ((pathGraph 4).induce ({1, 2} : Set (Fin 4))).Adj ⟨1, by simp⟩ ⟨2, by simp⟩ := by
    rw [induce_adj, pathGraph_adj]; decide
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Reachable.rfl
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact Reachable.rfl

private lemma pathGraph_four_reach_one_compl_zero (x : Fin 4) (hx : x ≠ 0) :
    ((pathGraph 4).induce ({0}ᶜ : Set (Fin 4))).Reachable ⟨1, by decide⟩ ⟨x, hx⟩ := by
  have h12 : ((pathGraph 4).induce ({0}ᶜ : Set (Fin 4))).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by
    rw [induce_adj, pathGraph_adj]; decide
  have h23 : ((pathGraph 4).induce ({0}ᶜ : Set (Fin 4))).Adj ⟨2, by decide⟩ ⟨3, by decide⟩ := by
    rw [induce_adj, pathGraph_adj]; decide
  fin_cases x
  · exact (hx rfl).elim
  · exact Reachable.rfl
  · exact h12.reachable
  · exact h12.reachable.trans h23.reachable

private lemma pathGraph_four_reach_zero_compl_three (x : Fin 4) (hx : x ≠ 3) :
    ((pathGraph 4).induce ({3}ᶜ : Set (Fin 4))).Reachable ⟨0, by decide⟩ ⟨x, hx⟩ := by
  have h01 : ((pathGraph 4).induce ({3}ᶜ : Set (Fin 4))).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    rw [induce_adj, pathGraph_adj]; decide
  have h12 : ((pathGraph 4).induce ({3}ᶜ : Set (Fin 4))).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by
    rw [induce_adj, pathGraph_adj]; decide
  fin_cases x
  · exact Reachable.rfl
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact (hx rfl).elim

/-- The hull extreme points of `Set.univ` in `pathGraph 4` are precisely its two leaves
`{0, 3}`. -/
theorem hullExt_treeVertexConvexity_pathGraph_four_univ :
    Set.hullExt (pathGraph 4).treeVertexConvexity Set.univ = {0, 3} := by
  ext w
  rw [mem_hullExt_treeVertexConvexity_iff_pairwise]
  fin_cases w
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨Set.mem_univ 0, fun u hu v hv ↦
      (pathGraph_four_reach_one_compl_zero u hu.2).symm.trans
        (pathGraph_four_reach_one_compl_zero v hv.2)⟩⟩
  · refine ⟨fun ⟨_, h⟩ ↦ False.elim ?_, fun h ↦ by simp at h⟩
    exact not_reachable_induce_compl_of_lt_lt
      0 1 2 (by decide) (by decide) (by decide) (by decide)
      (h ⟨Set.mem_univ 0, by decide⟩ ⟨Set.mem_univ 2, by decide⟩)
  · refine ⟨fun ⟨_, h⟩ ↦ False.elim ?_, fun h ↦ by simp at h⟩
    exact not_reachable_induce_compl_of_lt_lt
      1 2 3 (by decide) (by decide) (by decide) (by decide)
      (h ⟨Set.mem_univ 1, by decide⟩ ⟨Set.mem_univ 3, by decide⟩)
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨Set.mem_univ 3, fun u hu v hv ↦
      (pathGraph_four_reach_zero_compl_three u hu.2).symm.trans
        (pathGraph_four_reach_zero_compl_three v hv.2)⟩⟩

/-- The tree-vertex convex hull of `{0, 3}` in `pathGraph 4` is all of `Set.univ`. -/
theorem convexityHull_treeVertexConvexity_pathGraph_four_zero_three :
    Set.convexityHull (pathGraph 4).treeVertexConvexity {0, 3} = Set.univ := by
  rw [← hullExt_treeVertexConvexity_pathGraph_four_univ]
  exact isTree_pathGraph_four.convexityHull_hullExt_treeVertexConvexity_mem
    isTree_pathGraph_four.connected.univ_mem_treeVertexConvexity

/-- The hull extreme points of `{0, 2, 3}` in `pathGraph 4` are `{0, 3}`. -/
theorem hullExt_treeVertexConvexity_pathGraph_four_zero_two_three :
    Set.hullExt (pathGraph 4).treeVertexConvexity {0, 2, 3} = {0, 3} := by
  ext w
  rw [mem_hullExt_treeVertexConvexity_iff_pairwise]
  fin_cases w
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨by simp, fun u hu v hv ↦
      (pathGraph_four_reach_one_compl_zero u hu.2).symm.trans
        (pathGraph_four_reach_one_compl_zero v hv.2)⟩⟩
  · simp
  · refine ⟨fun ⟨_, h⟩ ↦ False.elim ?_, fun h ↦ by simp at h⟩
    exact not_reachable_induce_compl_of_lt_lt
      0 2 3 (by decide) (by decide) (by decide) (by decide)
      (h ⟨by simp, by decide⟩ ⟨by simp, by decide⟩)
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨by simp, fun u hu v hv ↦
      (pathGraph_four_reach_zero_compl_three u hu.2).symm.trans
        (pathGraph_four_reach_zero_compl_three v hv.2)⟩⟩

end Examples

end SimpleGraph
