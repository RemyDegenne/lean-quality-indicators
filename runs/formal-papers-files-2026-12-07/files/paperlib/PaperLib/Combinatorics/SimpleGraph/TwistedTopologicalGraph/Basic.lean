/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.TwistedTopologicalGraph.OrderedPairs
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Finset.Sort
import TauCeti.Data.Sym.Sym2

/-!
# Simple Crossing Graphs, Thrackles, and Twisted Topological Graphs

This module develops abstract simple topological crossing graphs on `SimpleGraph V`, crossing
restrictions, thrackles, weak crossing isomorphisms, the twisted and convex crossing graphs induced
by a linear order on vertices, and the intrinsic isomorphism-invariant predicate
`PaperLib.SimpleGraph.IsTwistedTopological`, together with finite separation witnesses. All
results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.IsSimpleCrossing`: predicate asserting that a graph on `Sym2 V` only
  relates vertex-disjoint edges of `G`.
* `PaperLib.SimpleGraph.crossingRestrict`: restriction of a crossing graph to the edges of a
  graph.
* `PaperLib.SimpleGraph.IsThrackle`: simple crossing graph in which every pair of vertex-disjoint
  edges crosses.
* `PaperLib.SimpleGraph.Iso.IsWeakCrossingIso`,
  `PaperLib.SimpleGraph.Iso.IsWeakCrossingIso.crossingIso`,
  `PaperLib.SimpleGraph.IsWeaklyCrossingIso`: weak isomorphism of graphs equipped with crossing
  relations and the induced isomorphism on unordered pairs.
* `PaperLib.SimpleGraph.twistedCrossing`, `PaperLib.SimpleGraph.convexCrossing`: crossing graphs
  induced by nested (`PaperLib.Sym2.IsNested`) and interleaved (`PaperLib.Sym2.IsInterleaved`)
  edges under a linear order on vertices.
* `PaperLib.SimpleGraph.IsTwistedTopological`: intrinsic existence of a vertex linear order
  realizing a crossing graph as `PaperLib.SimpleGraph.twistedCrossing`.

## Main results

* `PaperLib.SimpleGraph.IsSimpleCrossing.mono_graph`,
  `PaperLib.SimpleGraph.IsSimpleCrossing.mono_crossing`,
  `PaperLib.SimpleGraph.IsSimpleCrossing.crossingRestrict`,
  `PaperLib.SimpleGraph.IsSimpleCrossing.crossingRestrict_triangle_eq_bot`,
  `PaperLib.SimpleGraph.IsSimpleCrossing.two_mul_card_le_of_isClique`: hereditary closure, triangle
  vanishing, and matching upper bound `2 * S.card ≤ Fintype.card V` for crossing cliques.
* `PaperLib.SimpleGraph.Iso.IsWeakCrossingIso.isSimpleCrossing_iff`,
  `PaperLib.SimpleGraph.Iso.IsWeakCrossingIso.isThrackle_iff`,
  `PaperLib.SimpleGraph.Iso.IsWeakCrossingIso.isTwistedTopological_iff`,
  `PaperLib.SimpleGraph.IsWeaklyCrossingIso.isSimpleCrossing_iff`,
  `PaperLib.SimpleGraph.IsWeaklyCrossingIso.isThrackle_iff`,
  `PaperLib.SimpleGraph.IsWeaklyCrossingIso.isTwistedTopological_iff`: invariance of crossing
  predicates under weak crossing isomorphism.
* `PaperLib.SimpleGraph.isSimpleCrossing_twistedCrossing`,
  `PaperLib.SimpleGraph.isSimpleCrossing_convexCrossing`,
  `PaperLib.SimpleGraph.disjoint_twistedCrossing_convexCrossing`,
  `PaperLib.SimpleGraph.twistedCrossing_orderDual`,
  `PaperLib.SimpleGraph.convexCrossing_orderDual`,
  `PaperLib.SimpleGraph.comap_twistedCrossing_of_strictMono`,
  `PaperLib.SimpleGraph.comap_convexCrossing_of_strictMono`: structural properties of twisted and
  convex crossing graphs.
* `PaperLib.SimpleGraph.IsTwistedTopological.isSimpleCrossing`,
  `PaperLib.SimpleGraph.IsTwistedTopological.crossingRestrict`,
  `PaperLib.SimpleGraph.IsTwistedTopological.comap_of_injective`: closure of
  `PaperLib.SimpleGraph.IsTwistedTopological` under restriction and injective pullback.
* `PaperLib.SimpleGraph.isThrackle_top_twistedCrossing_fin_three`,
  `PaperLib.SimpleGraph.not_isThrackle_top_twistedCrossing_fin_four`,
  `PaperLib.SimpleGraph.not_isSimpleCrossing_top_top_fin_four`,
  `PaperLib.SimpleGraph.isTwistedTopological_top_twistedCrossing_fin_four`,
  `PaperLib.SimpleGraph.edgeSet_top_twistedCrossing_fin_four`,
  `PaperLib.SimpleGraph.not_isTwistedTopological_top_bot_fin_four`: finite separation witnesses on
  `Fin 3` and `Fin 4`.

## References

* J. Pach and P. K. Agarwal, *Combinatorial Geometry*, John Wiley & Sons, 1995,
  doi:10.1002/9781118033203.
* L. W. Beineke, R. J. Wilson, J. L. Gross, and T. W. Tucker, *Topics in Topological Graph
  Theory*, Cambridge University Press, 2009, doi:10.1017/cbo9781139087223.
* L. Lovász, J. Pach, and M. Szegedy, *On Conway's Thrackle Conjecture*, Discrete & Computational
  Geometry (1997), doi:10.1007/pl00009322.
* G. Cairns and Y. Nikolayevsky, *Bounds for Generalized Thrackles*, Discrete & Computational
  Geometry (2000), doi:10.1007/pl00009495.
* E. Ackerman, *On the Maximum Number of Edges in Topological Graphs with no Four Pairwise
  Crossing Edges*, Discrete & Computational Geometry (2009), doi:10.1007/s00454-009-9143-9.
* J. Pach and E. Sterling, *Conway's Conjecture for Monotone Thrackles*, The American Mathematical
  Monthly (2011), doi:10.4169/amer.math.monthly.118.06.544.

## Tags

simple graph, crossing graph, simple topological graph, thrackle, weak crossing isomorphism,
twisted topological graph, convex crossing graph
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section SimpleCrossing

variable {V : Type*}

/-- A graph `C` on `Sym2 V` is a simple crossing graph for `G` if every crossing relates two
edges of `G` that share no common endpoint. -/
@[expose]
def IsSimpleCrossing (G : SimpleGraph V) (C : SimpleGraph (Sym2 V)) : Prop :=
  (∀ ⦃e f : Sym2 V⦄, C.Adj e f → e ∈ G.edgeSet ∧ f ∈ G.edgeSet) ∧
    (∀ ⦃e f : Sym2 V⦄, C.Adj e f → ∀ x : V, ¬ (x ∈ e ∧ x ∈ f))

/-- Definitional equality for `PaperLib.SimpleGraph.IsSimpleCrossing`. -/
theorem isSimpleCrossing_def (G : SimpleGraph V) (C : SimpleGraph (Sym2 V)) :
    IsSimpleCrossing G C =
      ((∀ ⦃e f : Sym2 V⦄, C.Adj e f → e ∈ G.edgeSet ∧ f ∈ G.edgeSet) ∧
        (∀ ⦃e f : Sym2 V⦄, C.Adj e f → ∀ x : V, ¬ (x ∈ e ∧ x ∈ f))) :=
  rfl

/-- Unfolding equivalence for `PaperLib.SimpleGraph.IsSimpleCrossing`. -/
@[grind =]
theorem isSimpleCrossing_iff {G : SimpleGraph V} {C : SimpleGraph (Sym2 V)} :
    IsSimpleCrossing G C ↔
      (∀ ⦃e f : Sym2 V⦄, C.Adj e f → e ∈ G.edgeSet ∧ f ∈ G.edgeSet) ∧
        (∀ ⦃e f : Sym2 V⦄, C.Adj e f → ∀ x : V, ¬ (x ∈ e ∧ x ∈ f)) :=
  Iff.rfl

/-- The left pair of a simple crossing belongs to `G.edgeSet`. -/
theorem IsSimpleCrossing.edge_mem_left {G : SimpleGraph V} {C : SimpleGraph (Sym2 V)}
    (h : IsSimpleCrossing G C) {e f : Sym2 V} (hadj : C.Adj e f) : e ∈ G.edgeSet :=
  (h.1 hadj).1

/-- The right pair of a simple crossing belongs to `G.edgeSet`. -/
theorem IsSimpleCrossing.edge_mem_right {G : SimpleGraph V} {C : SimpleGraph (Sym2 V)}
    (h : IsSimpleCrossing G C) {e f : Sym2 V} (hadj : C.Adj e f) : f ∈ G.edgeSet :=
  (h.1 hadj).2

/-- Crossing edges in a simple crossing graph are vertex-disjoint. -/
theorem IsSimpleCrossing.not_mem_and_mem {G : SimpleGraph V} {C : SimpleGraph (Sym2 V)}
    (h : IsSimpleCrossing G C) {e f : Sym2 V} (hadj : C.Adj e f) (x : V) :
    ¬ (x ∈ e ∧ x ∈ f) :=
  h.2 hadj x

/-- The left pair of a simple crossing is non-diagonal. -/
theorem IsSimpleCrossing.not_isDiag_left {G : SimpleGraph V} {C : SimpleGraph (Sym2 V)}
    (h : IsSimpleCrossing G C) {e f : Sym2 V} (hadj : C.Adj e f) : ¬ e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (h.edge_mem_left hadj)

/-- The right pair of a simple crossing is non-diagonal. -/
theorem IsSimpleCrossing.not_isDiag_right {G : SimpleGraph V} {C : SimpleGraph (Sym2 V)}
    (h : IsSimpleCrossing G C) {e f : Sym2 V} (hadj : C.Adj e f) : ¬ f.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (h.edge_mem_right hadj)

/-- The edgeless crossing graph `⊥` is a simple crossing graph for every graph `G`. -/
@[simp]
theorem isSimpleCrossing_bot (G : SimpleGraph V) : IsSimpleCrossing G ⊥ :=
  ⟨fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩

/-- The edgeless graph `⊥` admits only the edgeless simple crossing graph `⊥`. -/
@[simp]
theorem bot_isSimpleCrossing_iff {C : SimpleGraph (Sym2 V)} :
    IsSimpleCrossing (⊥ : SimpleGraph V) C ↔ C = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff_forall_not_adj.mpr fun e f hadj ↦ ?_, ?_⟩
  · simpa using h.edge_mem_left hadj
  · rintro rfl
    exact isSimpleCrossing_bot ⊥

/-- Enlarging the underlying graph preserves `PaperLib.SimpleGraph.IsSimpleCrossing`. -/
theorem IsSimpleCrossing.mono_graph {G G' : SimpleGraph V} {C : SimpleGraph (Sym2 V)}
    (hGG' : G ≤ G') (h : IsSimpleCrossing G C) : IsSimpleCrossing G' C :=
  ⟨fun _ _ hadj ↦ ⟨edgeSet_mono hGG' (h.edge_mem_left hadj),
    edgeSet_mono hGG' (h.edge_mem_right hadj)⟩, h.2⟩

/-- Passing to a sparser crossing relation preserves `PaperLib.SimpleGraph.IsSimpleCrossing`. -/
theorem IsSimpleCrossing.mono_crossing {G : SimpleGraph V} {C C' : SimpleGraph (Sym2 V)}
    (hCC' : C' ≤ C) (h : IsSimpleCrossing G C) : IsSimpleCrossing G C' :=
  ⟨fun _ _ hadj ↦ h.1 (hCC' hadj), fun _ _ hadj ↦ h.2 (hCC' hadj)⟩

/-- Incident pairs sharing an endpoint cannot cross in any simple crossing graph. -/
theorem IsSimpleCrossing.not_adj_incident {G : SimpleGraph V} {C : SimpleGraph (Sym2 V)}
    (h : IsSimpleCrossing G C) (u v w : V) : ¬ C.Adj s(u, v) s(v, w) :=
  fun hadj ↦ h.not_mem_and_mem hadj v ⟨Sym2.mem_mk_right u v, Sym2.mem_mk_left v w⟩

/-- A pairwise crossing family of edges in a simple crossing graph forms a matching, hence has at
most `|V| / 2` edges: `2 * S.card ≤ Fintype.card V`. -/
theorem IsSimpleCrossing.two_mul_card_le_of_isClique [Fintype V] {G : SimpleGraph V}
    {C : SimpleGraph (Sym2 V)} {S : Finset (Sym2 V)} (hC : IsSimpleCrossing G C)
    (hS : (↑S : Set (Sym2 V)) ⊆ G.edgeSet) (hcl : C.IsClique (↑S : Set (Sym2 V))) :
    2 * S.card ≤ Fintype.card V := by
  classical
  have hdisj : (↑S : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e he f hf hef
    change Disjoint e.toFinset f.toFinset
    rw [Finset.disjoint_left]
    intro x hxe hxf
    rw [Sym2.mem_toFinset] at hxe hxf
    exact hC.not_mem_and_mem (hcl he hf hef) x ⟨hxe, hxf⟩
  have hcard : ∀ e ∈ S, (Sym2.toFinset e).card = 2 := fun e he ↦
    Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hS he))
  calc
    2 * S.card = S.card * 2 := Nat.mul_comm 2 S.card
    _ = ∑ e ∈ S, (Sym2.toFinset e).card := (Finset.sum_const_nat hcard).symm
    _ = (S.biUnion Sym2.toFinset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- Restrict a crossing graph `C` on `Sym2 V` to the edge set of `G`. -/
@[expose]
def crossingRestrict (G : SimpleGraph V) (C : SimpleGraph (Sym2 V)) : SimpleGraph (Sym2 V) where
  Adj e f := e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ C.Adj e f
  symm := ⟨fun _ _ ⟨he, hf, hadj⟩ ↦ ⟨hf, he, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ C.irrefl hadj⟩

/-- Definitional equality for `PaperLib.SimpleGraph.crossingRestrict`. -/
theorem crossingRestrict_def (G : SimpleGraph V) (C : SimpleGraph (Sym2 V)) :
    crossingRestrict G C =
      { Adj := fun e f ↦ e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ C.Adj e f
        symm := ⟨fun _ _ ⟨he, hf, hadj⟩ ↦ ⟨hf, he, hadj.symm⟩⟩
        loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ C.irrefl hadj⟩ } :=
  rfl

/-- Adjacency characterization in `PaperLib.SimpleGraph.crossingRestrict`. -/
@[simp, grind =]
theorem crossingRestrict_adj (G : SimpleGraph V) (C : SimpleGraph (Sym2 V)) (e f : Sym2 V) :
    (crossingRestrict G C).Adj e f ↔ e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ C.Adj e f :=
  Iff.rfl

/-- `PaperLib.SimpleGraph.crossingRestrict` is a subgraph of the ambient crossing graph. -/
theorem crossingRestrict_le (G : SimpleGraph V) (C : SimpleGraph (Sym2 V)) :
    crossingRestrict G C ≤ C :=
  fun _ _ h ↦ h.2.2

/-- Restricting any simple crossing graph to the edges of `H` yields a simple crossing graph
for `H`. -/
theorem IsSimpleCrossing.crossingRestrict {G' : SimpleGraph V} {C : SimpleGraph (Sym2 V)}
    (h : IsSimpleCrossing G' C) (H : SimpleGraph V) :
    IsSimpleCrossing H (crossingRestrict H C) :=
  ⟨fun _ _ ⟨he, hf, _⟩ ↦ ⟨he, hf⟩, fun _ _ ⟨_, _, hadj⟩ ↦ h.not_mem_and_mem hadj⟩

/-- Restricting a simple crossing graph of `G` back to `G` leaves it unchanged. -/
@[simp]
theorem IsSimpleCrossing.crossingRestrict_eq_self {G : SimpleGraph V} {C : SimpleGraph (Sym2 V)}
    (h : IsSimpleCrossing G C) : PaperLib.SimpleGraph.crossingRestrict G C = C := by
  ext e f
  exact ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨h.edge_mem_left hadj, h.edge_mem_right hadj, hadj⟩⟩

/-- Every subgraph whose edges lie among the three pairs of a vertex triple `{u, v, w}` has
edgeless crossing restriction in any simple crossing graph. -/
theorem IsSimpleCrossing.crossingRestrict_triangle_eq_bot {G H : SimpleGraph V}
    {C : SimpleGraph (Sym2 V)} (h : IsSimpleCrossing G C) {u v w : V}
    (hH : H.edgeSet ⊆ {s(u, v), s(v, w), s(u, w)}) :
    PaperLib.SimpleGraph.crossingRestrict H C = ⊥ := by
  rw [eq_bot_iff_forall_not_adj]
  rintro e f ⟨he, hf, hadj⟩
  rcases hH he with rfl | rfl | rfl <;> rcases hH hf with rfl | rfl | rfl
  · exact C.irrefl hadj
  · exact h.not_mem_and_mem hadj v ⟨Sym2.mem_mk_right u v, Sym2.mem_mk_left v w⟩
  · exact h.not_mem_and_mem hadj u ⟨Sym2.mem_mk_left u v, Sym2.mem_mk_left u w⟩
  · exact h.not_mem_and_mem hadj v ⟨Sym2.mem_mk_left v w, Sym2.mem_mk_right u v⟩
  · exact C.irrefl hadj
  · exact h.not_mem_and_mem hadj w ⟨Sym2.mem_mk_right v w, Sym2.mem_mk_right u w⟩
  · exact h.not_mem_and_mem hadj u ⟨Sym2.mem_mk_left u w, Sym2.mem_mk_left u v⟩
  · exact h.not_mem_and_mem hadj w ⟨Sym2.mem_mk_right u w, Sym2.mem_mk_right v w⟩
  · exact C.irrefl hadj

/-- A pair `(G, C)` is an abstract thrackle if `C` is a simple crossing graph for `G` in which
every pair of vertex-disjoint edges of `G` crosses. -/
@[expose]
def IsThrackle (G : SimpleGraph V) (C : SimpleGraph (Sym2 V)) : Prop :=
  IsSimpleCrossing G C ∧
    ∀ ⦃e f : Sym2 V⦄, e ∈ G.edgeSet → f ∈ G.edgeSet → (∀ x : V, ¬ (x ∈ e ∧ x ∈ f)) → C.Adj e f

/-- Definitional equality for `PaperLib.SimpleGraph.IsThrackle`. -/
theorem isThrackle_def (G : SimpleGraph V) (C : SimpleGraph (Sym2 V)) :
    IsThrackle G C =
      (IsSimpleCrossing G C ∧
        ∀ ⦃e f : Sym2 V⦄, e ∈ G.edgeSet → f ∈ G.edgeSet →
          (∀ x : V, ¬ (x ∈ e ∧ x ∈ f)) → C.Adj e f) :=
  rfl

/-- Unfolding equivalence for `PaperLib.SimpleGraph.IsThrackle`. -/
@[grind =]
theorem isThrackle_iff {G : SimpleGraph V} {C : SimpleGraph (Sym2 V)} :
    IsThrackle G C ↔
      IsSimpleCrossing G C ∧
        ∀ ⦃e f : Sym2 V⦄, e ∈ G.edgeSet → f ∈ G.edgeSet →
          (∀ x : V, ¬ (x ∈ e ∧ x ∈ f)) → C.Adj e f :=
  Iff.rfl

/-- Every thrackle is a simple crossing graph. -/
theorem IsThrackle.isSimpleCrossing {G : SimpleGraph V} {C : SimpleGraph (Sym2 V)}
    (h : IsThrackle G C) : IsSimpleCrossing G C :=
  h.1

/-- In a thrackle, any two vertex-disjoint edges of `G` are adjacent in `C`. -/
theorem IsThrackle.adj_of_disjoint {G : SimpleGraph V} {C : SimpleGraph (Sym2 V)}
    (h : IsThrackle G C) {e f : Sym2 V} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet)
    (hdisj : ∀ x : V, ¬ (x ∈ e ∧ x ∈ f)) : C.Adj e f :=
  h.2 he hf hdisj

/-- The edgeless pair `(⊥, ⊥)` is vacuously a thrackle. -/
@[simp]
theorem isThrackle_bot_bot : IsThrackle (⊥ : SimpleGraph V) ⊥ :=
  ⟨isSimpleCrossing_bot ⊥, fun _ _ he ↦ by simp at he⟩

/-- Subgraphs of a thrackle inherit a thrackle structure via
`PaperLib.SimpleGraph.crossingRestrict`. -/
theorem IsThrackle.crossingRestrict {G H : SimpleGraph V} {C : SimpleGraph (Sym2 V)}
    (hHG : H ≤ G) (hG : IsThrackle G C) : IsThrackle H (crossingRestrict H C) :=
  ⟨hG.isSimpleCrossing.crossingRestrict H,
    fun _ _ he hf hdisj ↦ ⟨he, hf, hG.adj_of_disjoint (edgeSet_mono hHG he)
      (edgeSet_mono hHG hf) hdisj⟩⟩

end SimpleCrossing

section WeakCrossingIso

variable {V₁ V₂ V₃ : Type*}

/-- A graph isomorphism `φ : G₁ ≃g G₂` is a weak crossing isomorphism from `(G₁, C₁)` to
`(G₂, C₂)` if pushing unordered pairs forward along `φ` preserves and reflects crossings. -/
@[expose]
def Iso.IsWeakCrossingIso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂)
    (C₁ : SimpleGraph (Sym2 V₁)) (C₂ : SimpleGraph (Sym2 V₂)) : Prop :=
  ∀ e f : Sym2 V₁, C₂.Adj (e.map φ) (f.map φ) ↔ C₁.Adj e f

/-- Definitional equality for `PaperLib.SimpleGraph.Iso.IsWeakCrossingIso`. -/
theorem Iso.isWeakCrossingIso_def {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂)
    (C₁ : SimpleGraph (Sym2 V₁)) (C₂ : SimpleGraph (Sym2 V₂)) :
    Iso.IsWeakCrossingIso φ C₁ C₂ = (∀ e f : Sym2 V₁, C₂.Adj (e.map φ) (f.map φ) ↔ C₁.Adj e f) :=
  rfl

/-- Unfolding equivalence for `PaperLib.SimpleGraph.Iso.IsWeakCrossingIso`. -/
@[grind =]
theorem Iso.isWeakCrossingIso_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {φ : G₁ ≃g G₂}
    {C₁ : SimpleGraph (Sym2 V₁)} {C₂ : SimpleGraph (Sym2 V₂)} :
    Iso.IsWeakCrossingIso φ C₁ C₂ ↔ ∀ e f : Sym2 V₁, C₂.Adj (e.map φ) (f.map φ) ↔ C₁.Adj e f :=
  Iff.rfl

/-- The graph isomorphism `C₁ ≃g C₂` on unordered pairs induced by a weak crossing isomorphism. -/
@[expose]
def Iso.IsWeakCrossingIso.crossingIso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {φ : G₁ ≃g G₂}
    {C₁ : SimpleGraph (Sym2 V₁)} {C₂ : SimpleGraph (Sym2 V₂)}
    (h : Iso.IsWeakCrossingIso φ C₁ C₂) : C₁ ≃g C₂ where
  toFun := Sym2.map φ
  invFun := Sym2.map φ.symm
  left_inv e := by
    rw [Sym2.map_map]
    simp
  right_inv e := by
    rw [Sym2.map_map]
    simp
  map_rel_iff' {e f} := h e f

/-- Action of `PaperLib.SimpleGraph.Iso.IsWeakCrossingIso.crossingIso` on an unordered pair
`e`. -/
@[simp]
theorem Iso.IsWeakCrossingIso.crossingIso_apply {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {φ : G₁ ≃g G₂} {C₁ : SimpleGraph (Sym2 V₁)} {C₂ : SimpleGraph (Sym2 V₂)}
    (h : Iso.IsWeakCrossingIso φ C₁ C₂) (e : Sym2 V₁) :
    h.crossingIso e = e.map φ :=
  rfl

/-- The identity graph isomorphism is a weak crossing isomorphism. -/
theorem Iso.IsWeakCrossingIso.refl (G : SimpleGraph V₁) (C : SimpleGraph (Sym2 V₁)) :
    Iso.IsWeakCrossingIso (_root_.SimpleGraph.Iso.refl : G ≃g G) C C := by
  intro e f
  simp

/-- The inverse of a weak crossing isomorphism is a weak crossing isomorphism. -/
theorem Iso.IsWeakCrossingIso.symm {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {φ : G₁ ≃g G₂}
    {C₁ : SimpleGraph (Sym2 V₁)} {C₂ : SimpleGraph (Sym2 V₂)}
    (h : Iso.IsWeakCrossingIso φ C₁ C₂) : Iso.IsWeakCrossingIso φ.symm C₂ C₁ := by
  intro e f
  rw [← h (e.map φ.symm) (f.map φ.symm), Sym2.map_map, Sym2.map_map]
  simp

/-- Composition of weak crossing isomorphisms. -/
theorem Iso.IsWeakCrossingIso.trans {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} {φ : G₁ ≃g G₂} {ψ : G₂ ≃g G₃}
    {C₁ : SimpleGraph (Sym2 V₁)} {C₂ : SimpleGraph (Sym2 V₂)} {C₃ : SimpleGraph (Sym2 V₃)}
    (hφ : Iso.IsWeakCrossingIso φ C₁ C₂) (hψ : Iso.IsWeakCrossingIso ψ C₂ C₃) :
    Iso.IsWeakCrossingIso (ψ.comp φ) C₁ C₃ := by
  intro e f
  change C₃.Adj (e.map (ψ ∘ φ)) (f.map (ψ ∘ φ)) ↔ C₁.Adj e f
  rw [← Sym2.map_map, ← Sym2.map_map, hψ, hφ]

private theorem Iso.IsWeakCrossingIso.isSimpleCrossing_of {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {φ : G₁ ≃g G₂} {C₁ : SimpleGraph (Sym2 V₁)}
    {C₂ : SimpleGraph (Sym2 V₂)} (hφ : Iso.IsWeakCrossingIso φ C₁ C₂)
    (hC₂ : IsSimpleCrossing G₂ C₂) : IsSimpleCrossing G₁ C₁ := by
  refine ⟨fun e f hadj ↦ ?_, fun e f hadj x ⟨hxe, hxf⟩ ↦ ?_⟩
  · have hadj' := (hφ e f).mpr hadj
    exact ⟨φ.map_mem_edgeSet_iff.mp (hC₂.edge_mem_left hadj'),
      φ.map_mem_edgeSet_iff.mp (hC₂.edge_mem_right hadj')⟩
  · exact hC₂.not_mem_and_mem ((hφ e f).mpr hadj) (φ x)
      ⟨Sym2.mem_map.mpr ⟨x, hxe, rfl⟩, Sym2.mem_map.mpr ⟨x, hxf, rfl⟩⟩

/-- Weak crossing isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsSimpleCrossing`. -/
theorem Iso.IsWeakCrossingIso.isSimpleCrossing_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {φ : G₁ ≃g G₂} {C₁ : SimpleGraph (Sym2 V₁)} {C₂ : SimpleGraph (Sym2 V₂)}
    (hφ : Iso.IsWeakCrossingIso φ C₁ C₂) :
    IsSimpleCrossing G₁ C₁ ↔ IsSimpleCrossing G₂ C₂ :=
  ⟨hφ.symm.isSimpleCrossing_of, hφ.isSimpleCrossing_of⟩

private theorem Iso.IsWeakCrossingIso.isThrackle_of {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {φ : G₁ ≃g G₂} {C₁ : SimpleGraph (Sym2 V₁)}
    {C₂ : SimpleGraph (Sym2 V₂)} (hφ : Iso.IsWeakCrossingIso φ C₁ C₂)
    (hC₂ : IsThrackle G₂ C₂) : IsThrackle G₁ C₁ := by
  refine ⟨hφ.isSimpleCrossing_of hC₂.isSimpleCrossing, fun e f he hf hdisj ↦ ?_⟩
  rw [← hφ e f]
  refine hC₂.adj_of_disjoint (φ.map_mem_edgeSet_iff.mpr he) (φ.map_mem_edgeSet_iff.mpr hf) ?_
  intro y ⟨hye, hyf⟩
  rw [Sym2.mem_map] at hye hyf
  rcases hye with ⟨x₁, hx₁, rfl⟩
  rcases hyf with ⟨x₂, hx₂, hx⟩
  obtain rfl := φ.injective hx
  exact hdisj _ ⟨hx₁, hx₂⟩

/-- Weak crossing isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsThrackle`. -/
theorem Iso.IsWeakCrossingIso.isThrackle_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {φ : G₁ ≃g G₂} {C₁ : SimpleGraph (Sym2 V₁)} {C₂ : SimpleGraph (Sym2 V₂)}
    (hφ : Iso.IsWeakCrossingIso φ C₁ C₂) :
    IsThrackle G₁ C₁ ↔ IsThrackle G₂ C₂ :=
  ⟨hφ.symm.isThrackle_of, hφ.isThrackle_of⟩

/-- A weak crossing isomorphism preserves and reflects emptiness of the crossing relation. -/
theorem Iso.IsWeakCrossingIso.eq_bot_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {φ : G₁ ≃g G₂} {C₁ : SimpleGraph (Sym2 V₁)} {C₂ : SimpleGraph (Sym2 V₂)}
    (hφ : Iso.IsWeakCrossingIso φ C₁ C₂) : C₁ = ⊥ ↔ C₂ = ⊥ := by
  simp only [eq_bot_iff_forall_not_adj]
  refine ⟨fun h e f hadj ↦ ?_, fun h e f hadj ↦ h (e.map φ) (f.map φ) ((hφ e f).mpr hadj)⟩
  exact h (e.map φ.symm) (f.map φ.symm) ((hφ.symm e f).mpr hadj)

/-- Two pairs `(G₁, C₁)` and `(G₂, C₂)` are weakly crossing-isomorphic if some graph isomorphism
`G₁ ≃g G₂` is a weak crossing isomorphism from `C₁` to `C₂`. -/
@[expose]
def IsWeaklyCrossingIso (G₁ : SimpleGraph V₁) (C₁ : SimpleGraph (Sym2 V₁))
    (G₂ : SimpleGraph V₂) (C₂ : SimpleGraph (Sym2 V₂)) : Prop :=
  ∃ φ : G₁ ≃g G₂, Iso.IsWeakCrossingIso φ C₁ C₂

/-- Definitional equality for `PaperLib.SimpleGraph.IsWeaklyCrossingIso`. -/
theorem isWeaklyCrossingIso_def (G₁ : SimpleGraph V₁) (C₁ : SimpleGraph (Sym2 V₁))
    (G₂ : SimpleGraph V₂) (C₂ : SimpleGraph (Sym2 V₂)) :
    IsWeaklyCrossingIso G₁ C₁ G₂ C₂ = ∃ φ : G₁ ≃g G₂, Iso.IsWeakCrossingIso φ C₁ C₂ :=
  rfl

/-- Unfolding equivalence for `PaperLib.SimpleGraph.IsWeaklyCrossingIso`. -/
@[grind =]
theorem isWeaklyCrossingIso_iff {G₁ : SimpleGraph V₁} {C₁ : SimpleGraph (Sym2 V₁)}
    {G₂ : SimpleGraph V₂} {C₂ : SimpleGraph (Sym2 V₂)} :
    IsWeaklyCrossingIso G₁ C₁ G₂ C₂ ↔ ∃ φ : G₁ ≃g G₂, Iso.IsWeakCrossingIso φ C₁ C₂ :=
  Iff.rfl

/-- `PaperLib.SimpleGraph.IsWeaklyCrossingIso` is reflexive. -/
theorem IsWeaklyCrossingIso.refl (G : SimpleGraph V₁) (C : SimpleGraph (Sym2 V₁)) :
    IsWeaklyCrossingIso G C G C :=
  ⟨_root_.SimpleGraph.Iso.refl, Iso.IsWeakCrossingIso.refl G C⟩

/-- `PaperLib.SimpleGraph.IsWeaklyCrossingIso` is symmetric. -/
@[symm]
theorem IsWeaklyCrossingIso.symm {G₁ : SimpleGraph V₁} {C₁ : SimpleGraph (Sym2 V₁)}
    {G₂ : SimpleGraph V₂} {C₂ : SimpleGraph (Sym2 V₂)}
    (h : IsWeaklyCrossingIso G₁ C₁ G₂ C₂) : IsWeaklyCrossingIso G₂ C₂ G₁ C₁ :=
  let ⟨φ, hφ⟩ := h
  ⟨φ.symm, hφ.symm⟩

/-- `PaperLib.SimpleGraph.IsWeaklyCrossingIso` is transitive. -/
theorem IsWeaklyCrossingIso.trans {G₁ : SimpleGraph V₁} {C₁ : SimpleGraph (Sym2 V₁)}
    {G₂ : SimpleGraph V₂} {C₂ : SimpleGraph (Sym2 V₂)}
    {G₃ : SimpleGraph V₃} {C₃ : SimpleGraph (Sym2 V₃)}
    (h₁₂ : IsWeaklyCrossingIso G₁ C₁ G₂ C₂) (h₂₃ : IsWeaklyCrossingIso G₂ C₂ G₃ C₃) :
    IsWeaklyCrossingIso G₁ C₁ G₃ C₃ :=
  let ⟨φ, hφ⟩ := h₁₂
  let ⟨ψ, hψ⟩ := h₂₃
  ⟨ψ.comp φ, hφ.trans hψ⟩

/-- Weakly crossing-isomorphic pairs simultaneously satisfy
`PaperLib.SimpleGraph.IsSimpleCrossing`. -/
theorem IsWeaklyCrossingIso.isSimpleCrossing_iff {G₁ : SimpleGraph V₁}
    {C₁ : SimpleGraph (Sym2 V₁)} {G₂ : SimpleGraph V₂} {C₂ : SimpleGraph (Sym2 V₂)}
    (h : IsWeaklyCrossingIso G₁ C₁ G₂ C₂) :
    IsSimpleCrossing G₁ C₁ ↔ IsSimpleCrossing G₂ C₂ :=
  let ⟨_, hφ⟩ := h
  hφ.isSimpleCrossing_iff

/-- Weakly crossing-isomorphic pairs simultaneously satisfy `PaperLib.SimpleGraph.IsThrackle`. -/
theorem IsWeaklyCrossingIso.isThrackle_iff {G₁ : SimpleGraph V₁}
    {C₁ : SimpleGraph (Sym2 V₁)} {G₂ : SimpleGraph V₂} {C₂ : SimpleGraph (Sym2 V₂)}
    (h : IsWeaklyCrossingIso G₁ C₁ G₂ C₂) :
    IsThrackle G₁ C₁ ↔ IsThrackle G₂ C₂ :=
  let ⟨_, hφ⟩ := h
  hφ.isThrackle_iff

/-- Weakly crossing-isomorphic pairs simultaneously have edgeless crossing graphs. -/
theorem IsWeaklyCrossingIso.eq_bot_iff {G₁ : SimpleGraph V₁} {C₁ : SimpleGraph (Sym2 V₁)}
    {G₂ : SimpleGraph V₂} {C₂ : SimpleGraph (Sym2 V₂)}
    (h : IsWeaklyCrossingIso G₁ C₁ G₂ C₂) : C₁ = ⊥ ↔ C₂ = ⊥ :=
  let ⟨_, hφ⟩ := h
  hφ.eq_bot_iff

end WeakCrossingIso

section OrderedCrossing

variable {V : Type*} [LinearOrder V]

private theorem mem_edgeSet_iff_adj_inf_sup (G : SimpleGraph V) (e : Sym2 V) :
    e ∈ G.edgeSet ↔ G.Adj e.inf e.sup := by
  conv_lhs => rw [← Sym2.sortEquiv.left_inv e]
  exact G.mem_edgeSet

/-- The twisted crossing graph of a simple graph on a linearly ordered vertex set: two edges of
`G` cross precisely when their endpoint pairs are strictly nested (`PaperLib.Sym2.IsNested`). -/
@[expose]
def twistedCrossing (G : SimpleGraph V) : SimpleGraph (Sym2 V) where
  Adj e f := e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ PaperLib.Sym2.IsNested e f
  symm := ⟨fun _ _ ⟨he, hf, h⟩ ↦ ⟨hf, he, h.symm⟩⟩
  loopless := ⟨fun e ⟨_, _, h⟩ ↦ PaperLib.Sym2.not_isNested_self e h⟩

/-- Definitional equality for `PaperLib.SimpleGraph.twistedCrossing`. -/
theorem twistedCrossing_def (G : SimpleGraph V) :
    twistedCrossing G =
      { Adj := fun e f ↦ e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ PaperLib.Sym2.IsNested e f
        symm := ⟨fun _ _ ⟨he, hf, h⟩ ↦ ⟨hf, he, h.symm⟩⟩
        loopless := ⟨fun e ⟨_, _, h⟩ ↦ PaperLib.Sym2.not_isNested_self e h⟩ } :=
  rfl

/-- Adjacency characterization in `PaperLib.SimpleGraph.twistedCrossing`. -/
@[simp, grind =]
theorem twistedCrossing_adj (G : SimpleGraph V) (e f : Sym2 V) :
    (twistedCrossing G).Adj e f ↔ e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ PaperLib.Sym2.IsNested e f :=
  Iff.rfl

/-- Decidability of adjacency in `PaperLib.SimpleGraph.twistedCrossing`. -/
instance instDecidableRelTwistedCrossingAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (twistedCrossing G).Adj := fun e f ↦
  decidable_of_iff
    (G.Adj e.inf e.sup ∧ G.Adj f.inf f.sup ∧ PaperLib.Sym2.IsNested e f) <| by
      rw [twistedCrossing_adj, mem_edgeSet_iff_adj_inf_sup, mem_edgeSet_iff_adj_inf_sup]

/-- `PaperLib.SimpleGraph.twistedCrossing` is always a simple crossing graph for `G`. -/
theorem isSimpleCrossing_twistedCrossing (G : SimpleGraph V) :
    IsSimpleCrossing G (twistedCrossing G) :=
  ⟨fun _ _ ⟨he, hf, _⟩ ↦ ⟨he, hf⟩, fun _ _ ⟨_, _, h⟩ ↦ h.disjoint⟩

/-- The twisted crossing graph of the edgeless graph `⊥` is `⊥`. -/
@[simp]
theorem twistedCrossing_bot : twistedCrossing (⊥ : SimpleGraph V) = ⊥ :=
  bot_isSimpleCrossing_iff.mp (isSimpleCrossing_twistedCrossing ⊥)

/-- `PaperLib.SimpleGraph.twistedCrossing` is monotone with respect to subgraph inclusion. -/
theorem twistedCrossing_mono {G H : SimpleGraph V} (h : G ≤ H) :
    twistedCrossing G ≤ twistedCrossing H :=
  fun _ _ ⟨he, hf, hnest⟩ ↦ ⟨edgeSet_mono h he, edgeSet_mono h hf, hnest⟩

/-- Restricting `twistedCrossing G` to a subgraph `H ≤ G` recovers `twistedCrossing H`. -/
@[simp]
theorem crossingRestrict_twistedCrossing {G H : SimpleGraph V} (hHG : H ≤ G) :
    crossingRestrict H (twistedCrossing G) = twistedCrossing H := by
  ext e f
  simp only [crossingRestrict_adj, twistedCrossing_adj]
  exact ⟨fun ⟨he, hf, _, _, hnest⟩ ↦ ⟨he, hf, hnest⟩,
    fun ⟨he, hf, hnest⟩ ↦ ⟨he, hf, edgeSet_mono hHG he, edgeSet_mono hHG hf, hnest⟩⟩

/-- `PaperLib.SimpleGraph.twistedCrossing` is invariant under reversing the vertex linear
order. -/
@[simp]
theorem twistedCrossing_orderDual (G : SimpleGraph V) :
    @twistedCrossing Vᵒᵈ _ G = twistedCrossing G := by
  ext e f
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    @PaperLib.Sym2.isNested_orderDual_iff V _ e f

/-- Pulling back a graph along a strictly monotone map commutes with
`PaperLib.SimpleGraph.twistedCrossing`. -/
theorem comap_twistedCrossing_of_strictMono {W : Type*} [LinearOrder W] (G : SimpleGraph W)
    {f : V → W} (hf : StrictMono f) :
    twistedCrossing (G.comap f) = (twistedCrossing G).comap (Sym2.map f) := by
  ext e₁ e₂
  simp [twistedCrossing_adj, PaperLib.Sym2.IsNested.map_iff_of_strictMono hf]

/-- The convex crossing graph of a simple graph on a linearly ordered vertex set: two edges of
`G` cross precisely when their endpoint pairs are strictly interleaved
(`PaperLib.Sym2.IsInterleaved`). -/
@[expose]
def convexCrossing (G : SimpleGraph V) : SimpleGraph (Sym2 V) where
  Adj e f := e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ PaperLib.Sym2.IsInterleaved e f
  symm := ⟨fun _ _ ⟨he, hf, h⟩ ↦ ⟨hf, he, h.symm⟩⟩
  loopless := ⟨fun e ⟨_, _, h⟩ ↦ PaperLib.Sym2.not_isInterleaved_self e h⟩

/-- Definitional equality for `PaperLib.SimpleGraph.convexCrossing`. -/
theorem convexCrossing_def (G : SimpleGraph V) :
    convexCrossing G =
      { Adj := fun e f ↦ e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ PaperLib.Sym2.IsInterleaved e f
        symm := ⟨fun _ _ ⟨he, hf, h⟩ ↦ ⟨hf, he, h.symm⟩⟩
        loopless := ⟨fun e ⟨_, _, h⟩ ↦ PaperLib.Sym2.not_isInterleaved_self e h⟩ } :=
  rfl

/-- Adjacency characterization in `PaperLib.SimpleGraph.convexCrossing`. -/
@[simp, grind =]
theorem convexCrossing_adj (G : SimpleGraph V) (e f : Sym2 V) :
    (convexCrossing G).Adj e f ↔
      e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ PaperLib.Sym2.IsInterleaved e f :=
  Iff.rfl

/-- Decidability of adjacency in `PaperLib.SimpleGraph.convexCrossing`. -/
instance instDecidableRelConvexCrossingAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (convexCrossing G).Adj := fun e f ↦
  decidable_of_iff
    (G.Adj e.inf e.sup ∧ G.Adj f.inf f.sup ∧ PaperLib.Sym2.IsInterleaved e f) <| by
      rw [convexCrossing_adj, mem_edgeSet_iff_adj_inf_sup, mem_edgeSet_iff_adj_inf_sup]

/-- `PaperLib.SimpleGraph.convexCrossing` is always a simple crossing graph for `G`. -/
theorem isSimpleCrossing_convexCrossing (G : SimpleGraph V) :
    IsSimpleCrossing G (convexCrossing G) :=
  ⟨fun _ _ ⟨he, hf, _⟩ ↦ ⟨he, hf⟩, fun _ _ ⟨_, _, h⟩ ↦ h.disjoint⟩

/-- The convex crossing graph of the edgeless graph `⊥` is `⊥`. -/
@[simp]
theorem convexCrossing_bot : convexCrossing (⊥ : SimpleGraph V) = ⊥ :=
  bot_isSimpleCrossing_iff.mp (isSimpleCrossing_convexCrossing ⊥)

/-- `PaperLib.SimpleGraph.convexCrossing` is monotone with respect to subgraph inclusion. -/
theorem convexCrossing_mono {G H : SimpleGraph V} (h : G ≤ H) :
    convexCrossing G ≤ convexCrossing H :=
  fun _ _ ⟨he, hf, hint⟩ ↦ ⟨edgeSet_mono h he, edgeSet_mono h hf, hint⟩

/-- Restricting `convexCrossing G` to a subgraph `H ≤ G` recovers `convexCrossing H`. -/
@[simp]
theorem crossingRestrict_convexCrossing {G H : SimpleGraph V} (hHG : H ≤ G) :
    crossingRestrict H (convexCrossing G) = convexCrossing H := by
  ext e f
  simp only [crossingRestrict_adj, convexCrossing_adj]
  exact ⟨fun ⟨he, hf, _, _, hint⟩ ↦ ⟨he, hf, hint⟩,
    fun ⟨he, hf, hint⟩ ↦ ⟨he, hf, edgeSet_mono hHG he, edgeSet_mono hHG hf, hint⟩⟩

/-- `PaperLib.SimpleGraph.convexCrossing` is invariant under reversing the vertex linear order. -/
@[simp]
theorem convexCrossing_orderDual (G : SimpleGraph V) :
    @convexCrossing Vᵒᵈ _ G = convexCrossing G := by
  ext e f
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    @PaperLib.Sym2.isInterleaved_orderDual_iff V _ e f

/-- Pulling back a graph along a strictly monotone map commutes with
`PaperLib.SimpleGraph.convexCrossing`. -/
theorem comap_convexCrossing_of_strictMono {W : Type*} [LinearOrder W] (G : SimpleGraph W)
    {f : V → W} (hf : StrictMono f) :
    convexCrossing (G.comap f) = (convexCrossing G).comap (Sym2.map f) := by
  ext e₁ e₂
  simp [convexCrossing_adj, PaperLib.Sym2.IsInterleaved.map_iff_of_strictMono hf]

/-- The twisted and convex crossing graphs of `G` have disjoint edge sets. -/
theorem disjoint_twistedCrossing_convexCrossing (G : SimpleGraph V) :
    Disjoint (twistedCrossing G) (convexCrossing G) := by
  rw [disjoint_iff_inf_le]
  rintro e f ⟨⟨_, _, hnest⟩, ⟨_, _, hint⟩⟩
  exact hnest.not_isInterleaved hint

end OrderedCrossing

section IsTwistedTopological

variable {V V₁ V₂ : Type*}

/-- A crossing graph `(G, C)` is twisted topological if `V` admits a linear order realizing `C`
as the twisted crossing graph of `G`. -/
@[expose]
def IsTwistedTopological (G : SimpleGraph V) (C : SimpleGraph (Sym2 V)) : Prop :=
  ∃ inst : LinearOrder V, C = @twistedCrossing V inst G

/-- Definitional equality for `PaperLib.SimpleGraph.IsTwistedTopological`. -/
theorem isTwistedTopological_def (G : SimpleGraph V) (C : SimpleGraph (Sym2 V)) :
    IsTwistedTopological G C = ∃ inst : LinearOrder V, C = @twistedCrossing V inst G :=
  rfl

/-- Unfolding equivalence for `PaperLib.SimpleGraph.IsTwistedTopological`. -/
@[grind =]
theorem isTwistedTopological_iff {G : SimpleGraph V} {C : SimpleGraph (Sym2 V)} :
    IsTwistedTopological G C ↔ ∃ inst : LinearOrder V, C = @twistedCrossing V inst G :=
  Iff.rfl

/-- Every `PaperLib.SimpleGraph.twistedCrossing` over a linearly ordered vertex type satisfies
`PaperLib.SimpleGraph.IsTwistedTopological`. -/
theorem isTwistedTopological_twistedCrossing [inst : LinearOrder V] (G : SimpleGraph V) :
    IsTwistedTopological G (twistedCrossing G) :=
  ⟨inst, rfl⟩

/-- Every twisted topological graph is a simple crossing graph. -/
theorem IsTwistedTopological.isSimpleCrossing {G : SimpleGraph V} {C : SimpleGraph (Sym2 V)}
    (h : IsTwistedTopological G C) : IsSimpleCrossing G C := by
  rcases h with ⟨inst, rfl⟩
  exact @isSimpleCrossing_twistedCrossing V inst G

/-- The edgeless pair `(⊥, ⊥)` is always a twisted topological graph. -/
@[simp]
theorem isTwistedTopological_bot_bot : IsTwistedTopological (⊥ : SimpleGraph V) ⊥ := by
  classical
  let inst : LinearOrder V := linearOrderOfSTO WellOrderingRel
  exact ⟨inst, (@twistedCrossing_bot V inst).symm⟩

/-- Subgraphs of a twisted topological graph inherit a twisted topological structure via
`PaperLib.SimpleGraph.crossingRestrict`. -/
theorem IsTwistedTopological.crossingRestrict {G H : SimpleGraph V} {C : SimpleGraph (Sym2 V)}
    (hHG : H ≤ G) (hG : IsTwistedTopological G C) :
    IsTwistedTopological H (crossingRestrict H C) := by
  rcases hG with ⟨inst, rfl⟩
  exact ⟨inst, @crossingRestrict_twistedCrossing V inst G H hHG⟩

/-- Pulling back a twisted topological graph along an injective vertex map yields a twisted
topological graph. -/
theorem IsTwistedTopological.comap_of_injective {G : SimpleGraph V₂} {C : SimpleGraph (Sym2 V₂)}
    {f : V₁ → V₂} (hf : Function.Injective f) (hG : IsTwistedTopological G C) :
    IsTwistedTopological (G.comap f) (C.comap (Sym2.map f)) := by
  rcases hG with ⟨inst₂, rfl⟩
  let inst₁ : LinearOrder V₁ := @LinearOrder.lift' V₁ V₂ inst₂ f hf
  have hmono : @StrictMono V₁ V₂ inst₁.toPreorder inst₂.toPreorder f := fun _ _ h ↦ h
  exact ⟨inst₁, (@comap_twistedCrossing_of_strictMono V₁ inst₁ V₂ inst₂ G f hmono).symm⟩

private theorem Iso.IsWeakCrossingIso.isTwistedTopological_of {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {φ : G₁ ≃g G₂} {C₁ : SimpleGraph (Sym2 V₁)}
    {C₂ : SimpleGraph (Sym2 V₂)} (hφ : Iso.IsWeakCrossingIso φ C₁ C₂)
    (hC₂ : IsTwistedTopological G₂ C₂) : IsTwistedTopological G₁ C₁ := by
  have hG : G₁ = G₂.comap φ := by
    ext u v
    exact φ.map_adj_iff.symm
  have hC : C₁ = C₂.comap (Sym2.map φ) := by
    ext e f
    exact (hφ e f).symm
  rw [hG, hC]
  exact hC₂.comap_of_injective φ.injective

/-- Weak crossing isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsTwistedTopological`. -/
theorem Iso.IsWeakCrossingIso.isTwistedTopological_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {φ : G₁ ≃g G₂} {C₁ : SimpleGraph (Sym2 V₁)} {C₂ : SimpleGraph (Sym2 V₂)}
    (hφ : Iso.IsWeakCrossingIso φ C₁ C₂) :
    IsTwistedTopological G₁ C₁ ↔ IsTwistedTopological G₂ C₂ :=
  ⟨hφ.symm.isTwistedTopological_of, hφ.isTwistedTopological_of⟩

/-- Weakly crossing-isomorphic pairs simultaneously satisfy
`PaperLib.SimpleGraph.IsTwistedTopological`. -/
theorem IsWeaklyCrossingIso.isTwistedTopological_iff {G₁ : SimpleGraph V₁}
    {C₁ : SimpleGraph (Sym2 V₁)} {G₂ : SimpleGraph V₂} {C₂ : SimpleGraph (Sym2 V₂)}
    (h : IsWeaklyCrossingIso G₁ C₁ G₂ C₂) :
    IsTwistedTopological G₁ C₁ ↔ IsTwistedTopological G₂ C₂ :=
  let ⟨_, hφ⟩ := h
  hφ.isTwistedTopological_iff

end IsTwistedTopological

section SeparationWitnesses

/-- Positive witness for `PaperLib.SimpleGraph.IsSimpleCrossing` on `Fin 4`. -/
theorem isSimpleCrossing_top_twistedCrossing_fin_four :
    IsSimpleCrossing (⊤ : SimpleGraph (Fin 4)) (twistedCrossing (⊤ : SimpleGraph (Fin 4))) :=
  isSimpleCrossing_twistedCrossing ⊤

/-- Negative witness for `PaperLib.SimpleGraph.IsSimpleCrossing` on `Fin 4`. -/
theorem not_isSimpleCrossing_top_top_fin_four :
    ¬ IsSimpleCrossing (⊤ : SimpleGraph (Fin 4)) ⊤ := by
  intro h
  refine h.not_adj_incident 0 1 2 ?_
  rw [top_adj]
  decide

/-- Positive witness for `PaperLib.SimpleGraph.IsThrackle` on `Fin 3`. -/
theorem isThrackle_top_twistedCrossing_fin_three :
    IsThrackle (⊤ : SimpleGraph (Fin 3)) (twistedCrossing (⊤ : SimpleGraph (Fin 3))) := by
  refine ⟨isSimpleCrossing_twistedCrossing ⊤, ?_⟩
  intro e f he hf hdisj
  exfalso
  revert e f he hf hdisj
  decide

/-- Negative witness for `PaperLib.SimpleGraph.IsThrackle` on `Fin 4`: the disjoint edges `s(0, 1)`
and `s(2, 3)` of `K_4` are separated rather than nested. -/
theorem not_isThrackle_top_twistedCrossing_fin_four :
    ¬ IsThrackle (⊤ : SimpleGraph (Fin 4)) (twistedCrossing (⊤ : SimpleGraph (Fin 4))) := by
  intro h
  have he : s((0 : Fin 4), 1) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by decide
  have hf : s((2 : Fin 4), 3) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by decide
  have hdisj : ∀ x : Fin 4, ¬ (x ∈ s((0 : Fin 4), 1) ∧ x ∈ s((2 : Fin 4), 3)) := by decide
  have hadj := h.adj_of_disjoint he hf hdisj
  rw [twistedCrossing_adj] at hadj
  exact (by decide : ¬ PaperLib.Sym2.IsNested s((0 : Fin 4), 1) s((2 : Fin 4), 3)) hadj.2.2

/-- Positive witness for `PaperLib.SimpleGraph.IsTwistedTopological` on `Fin 4`. -/
theorem isTwistedTopological_top_twistedCrossing_fin_four :
    IsTwistedTopological (⊤ : SimpleGraph (Fin 4)) (twistedCrossing (⊤ : SimpleGraph (Fin 4))) :=
  isTwistedTopological_twistedCrossing ⊤

/-- On `Fin 4`, two unordered pairs cross in the standard twisted crossing graph of `K_4` if
and only if they are `s(0, 3)` and `s(1, 2)` (in either order). -/
theorem adj_top_twistedCrossing_fin_four_iff (e f : Sym2 (Fin 4)) :
    (twistedCrossing (⊤ : SimpleGraph (Fin 4))).Adj e f ↔
      s(e, f) = s(s((0 : Fin 4), 3), s(1, 2)) := by
  revert e f
  decide

/-- The edge set of the standard twisted crossing graph of `K_4` on `Fin 4` consists solely of
the crossing pair `{s(0, 3), s(1, 2)}`. -/
theorem edgeSet_top_twistedCrossing_fin_four :
    (twistedCrossing (⊤ : SimpleGraph (Fin 4))).edgeSet =
      {s(s((0 : Fin 4), 3), s(1, 2))} := by
  ext x
  induction x using Sym2.ind with
  | _ e f => rw [mem_edgeSet, adj_top_twistedCrossing_fin_four_iff, Set.mem_singleton_iff]

/-- Negative witness for `PaperLib.SimpleGraph.IsTwistedTopological` on `Fin 4`: in every linear
order on `Fin 4`, the four vertices form a chain `a < c < d < b` producing a twisted crossing
`s(a, b)` with `s(c, d)` in `K_4`. -/
theorem not_isTwistedTopological_top_bot_fin_four :
    ¬ IsTwistedTopological (⊤ : SimpleGraph (Fin 4)) ⊥ := by
  rintro ⟨inst, hbot⟩
  let φ := @Fintype.orderIsoFinOfCardEq (Fin 4) inst _ 4 (Fintype.card_fin 4)
  have hlt : ∀ {i j : Fin 4}, i < j → @LT.lt (Fin 4) inst.toLT (φ i) (φ j) := by
    intro i j hij
    rw [@lt_iff_le_not_ge (Fin 4) inst.toPreorder]
    exact ⟨φ.map_rel_iff.mpr hij.le, fun hji ↦ hij.not_ge (φ.map_rel_iff.mp hji)⟩
  have h01 : @LT.lt (Fin 4) inst.toLT (φ 0) (φ 1) := hlt (by decide)
  have h12 : @LT.lt (Fin 4) inst.toLT (φ 1) (φ 2) := hlt (by decide)
  have h23 : @LT.lt (Fin 4) inst.toLT (φ 2) (φ 3) := hlt (by decide)
  have h03 : @LT.lt (Fin 4) inst.toLT (φ 0) (φ 3) := hlt (by decide)
  have he : s(φ 0, φ 3) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by
    rw [mem_edgeSet, top_adj]
    exact fun h ↦ @lt_irrefl (Fin 4) inst.toPreorder _ (h ▸ h03)
  have hf : s(φ 1, φ 2) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by
    rw [mem_edgeSet, top_adj]
    exact fun h ↦ @lt_irrefl (Fin 4) inst.toPreorder _ (h ▸ h12)
  have hnest : @PaperLib.Sym2.IsNested (Fin 4) inst s(φ 0, φ 3) s(φ 1, φ 2) :=
    (@PaperLib.Sym2.isNested_mk_iff_of_lt (Fin 4) inst _ _ _ _ h03 h12).mpr (.inl ⟨h01, h23⟩)
  have hadj : (@twistedCrossing (Fin 4) inst ⊤).Adj s(φ 0, φ 3) s(φ 1, φ 2) :=
    ⟨he, hf, hnest⟩
  rw [← hbot] at hadj
  exact hadj

end SeparationWitnesses

end PaperLib.SimpleGraph
