module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.SimpleEmbedding
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Setoid.Partition

/-!
# Cut–Cycle Duality, Binary Homology, and Planar Partition Bijections on Ribbon Graphs

This module develops binary ($\mathbb{F}_2$) cut and cycle spaces on uncolored finite ribbon
graphs (`PaperLib.RibbonGraph`), proves planar cut–cycle duality (`M.cutSpace = M.dual.cycleSpace`
and `M.cycleSpace = M.dual.cutSpace`), establishes the bijections between connected vertex
partitions and dual bridge-free edge sets (and between two-part vertex partitions and binary cuts /
dual cycles), and verifies concrete witnesses on `planarSquareCycle`, `planarBouquet`, and
`torusBouquet`:

1. **Vertex–edge and face–edge incidence & `toSimpleGraph` edge bijection**: `IncidentVertexEdge`,
   `IncidentFaceEdge`, Poincaré duality exchange (`incidentVertexEdge_dual`,
   `incidentFaceEdge_dual`), the edge bijection `edgeEquivEdgeSet` for simple ribbon graphs,
   `toSimpleGraph_adj_iff_existsUnique_edge`, and `isConnected_iff_toSimpleGraph_connected`.
2. **$\mathbb{F}_2$ edge cochains, coboundary (cutspace), and boundary (cycle space)**:
   `edgeIndicator` and `edgeSupport`, the coboundary map `coboundary`, vertex stars `vertexStar`,
   the binary cut space `cutSpace`, the boundary map `boundary` with adjointness
   `sum_coboundary_mul`, the binary cycle space `cycleSpace` with its even-dart-parity
   characterization `mem_cycleSpace_iff_even_darts`, and binary face boundaries
   `binaryFaceBoundary`.
3. **Planar cut–cycle duality**: universal containment `cutSpace_le_dual_cycleSpace`, the
   connected dimension formulas `finrank_cutSpace` and `finrank_cycleSpace` (via
   `Matrix.rank_transpose` on the vertex–edge incidence matrix), and the planar equalities
   `cutSpace_eq_dual_cycleSpace` and `cycleSpace_eq_dual_cutSpace` together with bundled
   $\mathbb{F}_2$-linear equivalences `cutSpaceEquivDualCycleSpace` and
   `cycleSpaceEquivDualCutSpace`.
4. **Bridge-free subgraphs, cutsets of partitions, and planar partition–subgraph bijections**:
   `EdgeSubgraphAdj`, `EdgeSubgraphReachable`, and `IsBridgeFree` (characterized by cycle-support
   coverage in `isBridgeFree_iff_forall_exists_mem_cycleSpace`), partition cutsets `cutFinset`,
   connected vertex partitions `IsConnectedPartition`, dual partitions `dualPartition`, and the
   bundled equivalences `planarConnectedPartitionEquivDualBridgeFree`,
   `twoPartPartitionEquivCutSpace`, and `planarTwoPartPartitionEquivDualCycleSpace`.
5. **Concrete witnesses**: planar cut–cycle equality on `planarSquareCycle` (`C_4`) and
   `planarBouquet`, contrasted with strict containment `cutSpace < dual.cycleSpace` on the
   genus-one `torusBouquet`.

## Main declarations

* `PaperLib.RibbonGraph.IncidentVertexEdge`, `PaperLib.RibbonGraph.IncidentFaceEdge`,
  `PaperLib.RibbonGraph.edgeEquivEdgeSet`,
  `PaperLib.RibbonGraph.toSimpleGraph_adj_iff_existsUnique_edge`,
  `PaperLib.RibbonGraph.isConnected_iff_toSimpleGraph_connected`: incidence relations and
  `1`-skeleton edge/connectivity correspondence.
* `PaperLib.RibbonGraph.edgeIndicator`, `PaperLib.RibbonGraph.edgeSupport`,
  `PaperLib.RibbonGraph.coboundary`, `PaperLib.RibbonGraph.vertexStar`,
  `PaperLib.RibbonGraph.cutSpace`, `PaperLib.RibbonGraph.boundary`,
  `PaperLib.RibbonGraph.sum_coboundary_mul`, `PaperLib.RibbonGraph.cycleSpace`,
  `PaperLib.RibbonGraph.binaryFaceBoundary`: binary cochains, boundary/coboundary operators, and
  spaces.
* `PaperLib.RibbonGraph.cutSpace_le_dual_cycleSpace`, `PaperLib.RibbonGraph.finrank_cutSpace`,
  `PaperLib.RibbonGraph.finrank_cycleSpace`, `PaperLib.RibbonGraph.cutSpace_eq_dual_cycleSpace`,
  `PaperLib.RibbonGraph.cycleSpace_eq_dual_cutSpace`,
  `PaperLib.RibbonGraph.cutSpaceEquivDualCycleSpace`,
  `PaperLib.RibbonGraph.cycleSpaceEquivDualCutSpace`: dimension formulas and planar cut–cycle
  duality.
* `PaperLib.RibbonGraph.EdgeSubgraphAdj`, `PaperLib.RibbonGraph.EdgeSubgraphReachable`,
  `PaperLib.RibbonGraph.IsBridgeFree`, `PaperLib.RibbonGraph.cutFinset`,
  `PaperLib.RibbonGraph.IsConnectedPartition`, `PaperLib.RibbonGraph.dualPartition`,
  `PaperLib.RibbonGraph.planarConnectedPartitionEquivDualBridgeFree`,
  `PaperLib.RibbonGraph.twoPartPartitionEquivCutSpace`,
  `PaperLib.RibbonGraph.planarTwoPartPartitionEquivDualCycleSpace`: bridge-free subgraphs,
  partition cutsets, and planar duality bijections.
* `PaperLib.RibbonGraph.isPlanar_planarSquareCycle`,
  `PaperLib.RibbonGraph.cutSpace_planarSquareCycle`,
  `PaperLib.RibbonGraph.cutSpace_lt_dual_cycleSpace_torusBouquet`: concrete planar and toroidal
  witnesses.
-/

@[expose] public section

namespace PaperLib.RibbonGraph
open TauCeti

open scoped Matrix symmDiff

universe u

/-! ### Part 1: Vertex–Edge and Face–Edge Incidence & `toSimpleGraph` Edge Bijection -/

section IncidenceAndSkeleton

variable (M : RibbonGraph.{u})

/-- Vertex–edge incidence: vertex `v` is incident to edge `e` when some dart of `e` is based at
`v`. -/
def IncidentVertexEdge (v : M.Vertex) (e : M.Edge) : Prop :=
  ∃ d : M.D, M.vertexOf d = v ∧ M.edgeOf d = e

/-- Definitional equation for `RibbonGraph.IncidentVertexEdge`. -/
theorem incidentVertexEdge_def (v : M.Vertex) (e : M.Edge) :
    M.IncidentVertexEdge v e = (∃ d : M.D, M.vertexOf d = v ∧ M.edgeOf d = e) := (rfl)

/-- Characterization of `RibbonGraph.IncidentVertexEdge`. -/
@[simp, grind =] theorem incidentVertexEdge_iff (v : M.Vertex) (e : M.Edge) :
    M.IncidentVertexEdge v e ↔ ∃ d : M.D, M.vertexOf d = v ∧ M.edgeOf d = e := Iff.rfl

/-- Computable decidability of `RibbonGraph.IncidentVertexEdge`. -/
instance instDecidableIncidentVertexEdge (v : M.Vertex) (e : M.Edge) :
    Decidable (M.IncidentVertexEdge v e) :=
  inferInstanceAs (Decidable (∃ d : M.D, M.vertexOf d = v ∧ M.edgeOf d = e))

/-- Every dart witnesses incidence between its vertex and its edge. -/
theorem incidentVertexEdge_vertexOf_edgeOf (d : M.D) :
    M.IncidentVertexEdge (M.vertexOf d) (M.edgeOf d) := ⟨d, rfl, rfl⟩

/-- Face–edge incidence: face `f` is incident to edge `e` when some dart of `e` bounds `f`. -/
def IncidentFaceEdge (f : M.Face) (e : M.Edge) : Prop :=
  ∃ d : M.D, M.faceOf d = f ∧ M.edgeOf d = e

/-- Definitional equation for `RibbonGraph.IncidentFaceEdge`. -/
theorem incidentFaceEdge_def (f : M.Face) (e : M.Edge) :
    M.IncidentFaceEdge f e = (∃ d : M.D, M.faceOf d = f ∧ M.edgeOf d = e) := (rfl)

/-- Characterization of `RibbonGraph.IncidentFaceEdge`. -/
@[simp, grind =] theorem incidentFaceEdge_iff (f : M.Face) (e : M.Edge) :
    M.IncidentFaceEdge f e ↔ ∃ d : M.D, M.faceOf d = f ∧ M.edgeOf d = e := Iff.rfl

/-- Computable decidability of `RibbonGraph.IncidentFaceEdge`. -/
instance instDecidableIncidentFaceEdge (f : M.Face) (e : M.Edge) :
    Decidable (M.IncidentFaceEdge f e) :=
  inferInstanceAs (Decidable (∃ d : M.D, M.faceOf d = f ∧ M.edgeOf d = e))

/-- Every dart witnesses incidence between its face and its edge. -/
theorem incidentFaceEdge_faceOf_edgeOf (d : M.D) :
    M.IncidentFaceEdge (M.faceOf d) (M.edgeOf d) := ⟨d, rfl, rfl⟩

/-- Vertex–edge incidence in `M.dual` is face–edge incidence in `M`. -/
theorem incidentVertexEdge_dual (v : M.dual.Vertex) (e : M.dual.Edge) :
    M.dual.IncidentVertexEdge v e ↔ M.IncidentFaceEdge (M.dualVertexEquivFace v) e := by
  obtain ⟨d₀, hd₀⟩ := M.faceOf_surjective (M.dualVertexEquivFace v)
  have hv : v = M.dual.vertexOf d₀ := by
    apply M.dualVertexEquivFace.injective; rw [← hd₀, M.dualVertexEquivFace_vertexOf]
  subst hv; rw [M.dualVertexEquivFace_vertexOf]; rfl

/-- Face–edge incidence in `M.dual` is vertex–edge incidence in `M` along `dualFaceEquivVertex`. -/
theorem incidentFaceEdge_dual (f : M.dual.Face) (e : M.dual.Edge) :
    M.dual.IncidentFaceEdge f e ↔ M.IncidentVertexEdge (M.dualFaceEquivVertex f) e := by
  obtain ⟨d₀, hd₀⟩ := M.vertexOf_surjective (M.dualFaceEquivVertex f)
  have hf : f = M.dual.faceOf (M.edgeRev d₀) := by
    apply M.dualFaceEquivVertex.injective
    rw [← hd₀, M.dualFaceEquivVertex_faceOf, M.edgeRev_apply_apply]
  subst hf; rw [M.dualFaceEquivVertex_faceOf, M.edgeRev_apply_apply]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨M.edgeRev (d : M.D), ?_, M.edgeOf_edgeRev (d : M.D)⟩
    have h' := congrArg M.dualFaceEquivVertex hd
    rw [M.dualFaceEquivVertex_faceOf (d : M.D), M.dualFaceEquivVertex_faceOf (M.edgeRev d₀),
      M.edgeRev_apply_apply] at h'; exact h'
  · rintro ⟨d, hd, rfl⟩
    refine ⟨M.edgeRev d, ?_, M.edgeOf_edgeRev d⟩
    apply M.dualFaceEquivVertex.injective
    rw [M.dualFaceEquivVertex_faceOf (M.edgeRev d), M.dualFaceEquivVertex_faceOf (M.edgeRev d₀),
      M.edgeRev_apply_apply, M.edgeRev_apply_apply, hd]

/-- For a simple ribbon graph `M`, the canonical bijection between `M.Edge` and
`M.toSimpleGraph.edgeSet`. -/
noncomputable def edgeEquivEdgeSet {M : RibbonGraph.{u}} (hM : M.IsSimple) :
    M.Edge ≃ M.toSimpleGraph.edgeSet :=
  Equiv.ofBijective
    (Quotient.lift
      (fun d : M.D ↦
        (⟨s(M.vertexOf d, M.vertexOf (M.edgeRev d)), hM.toSimpleGraph_adj_of_dart d⟩ :
          M.toSimpleGraph.edgeSet))
      fun d₁ d₂ h ↦ by
        rcases (M.involutive_edgeRev.sameCycle_iff d₁ d₂).mp h with rfl | rfl
        · rfl
        · ext1; simp only [M.edgeRev_apply_apply, Sym2.eq_swap])
    ⟨fun e₁ e₂ h ↦ by
      obtain ⟨d₁, rfl⟩ := M.edgeOf_surjective e₁
      obtain ⟨d₂, rfl⟩ := M.edgeOf_surjective e₂
      have hinj := (M.isSimple_iff.mp hM).2
      have hsym : s(M.vertexOf d₁, M.vertexOf (M.edgeRev d₁)) =
          s(M.vertexOf d₂, M.vertexOf (M.edgeRev d₂)) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨hsrc, htgt⟩ | ⟨hsrc, htgt⟩
      · rw [hinj d₁ d₂ hsrc htgt]
      · have heq := hinj d₁ (M.edgeRev d₂) hsrc (by rw [M.edgeRev_apply_apply]; exact htgt)
        rw [heq, M.edgeOf_edgeRev],
     fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨_, d, rfl, rfl⟩ := (M.toSimpleGraph_adj u v).mp he; exact ⟨M.edgeOf d, rfl⟩⟩

/-- Evaluation of `edgeEquivEdgeSet` on `M.edgeOf d`. -/
@[simp]
theorem edgeEquivEdgeSet_edgeOf {M : RibbonGraph.{u}} (hM : M.IsSimple) (d : M.D) :
    edgeEquivEdgeSet hM (M.edgeOf d) =
      ⟨s(M.vertexOf d, M.vertexOf (M.edgeRev d)), hM.toSimpleGraph_adj_of_dart d⟩ := (rfl)

/-- In a simple ribbon graph, two vertices `u` and `v` are adjacent in `M.toSimpleGraph` if and
only if `u ≠ v` and there is a unique edge of `M` incident to both `u` and `v`. -/
theorem toSimpleGraph_adj_iff_existsUnique_edge {M : RibbonGraph.{u}} (hM : M.IsSimple)
    (u v : M.Vertex) :
    M.toSimpleGraph.Adj u v ↔
      u ≠ v ∧ ∃! e : M.Edge, M.IncidentVertexEdge u e ∧ M.IncidentVertexEdge v e := by
  rw [M.toSimpleGraph_adj]
  refine and_congr_right fun huv ↦ ⟨?_, ?_⟩
  · rintro ⟨d, rfl, rfl⟩
    refine ⟨M.edgeOf d, ⟨⟨d, rfl, rfl⟩, ⟨M.edgeRev d, rfl, M.edgeOf_edgeRev d⟩⟩, ?_⟩
    rintro e' ⟨⟨d₁, hd₁, he₁⟩, ⟨d₂, hd₂, he₂⟩⟩
    rcases M.edgeOf_eq_edgeOf_iff.mp (he₁.trans he₂.symm) with h12 | h12
    · subst h12; exact (huv (hd₁.symm.trans hd₂)).elim
    · have hrev : M.vertexOf (M.edgeRev d₁) = M.vertexOf (M.edgeRev d) := by
        rw [h12, M.edgeRev_apply_apply, hd₂]
      rw [← he₁, (M.isSimple_iff.mp hM).2 d₁ d hd₁ hrev]
  · rintro ⟨e, ⟨⟨d₁, rfl, rfl⟩, ⟨d₂, hd₂, he₂⟩⟩, _⟩
    rcases M.edgeOf_eq_edgeOf_iff.mp he₂.symm with h12 | h12
    · subst h12; exact (huv hd₂).elim
    · have hvd : M.vertexOf (M.edgeRev d₁) = v := by rw [h12, M.edgeRev_apply_apply, hd₂]
      exact ⟨d₁, rfl, hvd⟩

private theorem reachable_of_mem_monodromyGroup (g : Equiv.Perm M.D) (hg : g ∈ M.monodromyGroup)
    (d₀ : M.D) :
    M.toSimpleGraph.Reachable (M.vertexOf d₀) (M.vertexOf (g d₀)) := by
  rw [M.monodromyGroup_def] at hg
  induction hg using Subgroup.closure_induction generalizing d₀ with
  | mem ρ hρ =>
    rcases hρ with rfl | rfl
    · rw [M.vertexOf_rot]
    · by_cases heq : M.vertexOf d₀ = M.vertexOf (M.edgeRev d₀)
      · rw [heq]
      · exact SimpleGraph.Adj.reachable ((M.toSimpleGraph_adj _ _).mpr ⟨heq, d₀, rfl, rfl⟩)
  | one => exact SimpleGraph.Reachable.refl _
  | mul g₁ g₂ _ _ ih₁ ih₂ => exact SimpleGraph.Reachable.trans (ih₂ d₀) (ih₁ (g₂ d₀))
  | inv g _ ih =>
    have h : M.toSimpleGraph.Reachable (M.vertexOf (g⁻¹ d₀)) (M.vertexOf ((g * g⁻¹) d₀)) :=
      ih (g⁻¹ d₀)
    rw [mul_inv_cancel, Equiv.Perm.one_apply] at h; exact h.symm

/-- A ribbon graph with nonempty dart set is connected if and only if its `1`-skeleton
`M.toSimpleGraph` is connected. -/
theorem isConnected_iff_toSimpleGraph_connected (hD : Nonempty M.D) :
    M.IsConnected ↔ M.toSimpleGraph.Connected := by
  rw [M.isConnected_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨d₀⟩ := hD
  constructor
  · rintro ⟨_, hpre⟩
    refine ⟨M.vertexOf d₀, fun v ↦ ?_⟩
    obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
    obtain ⟨⟨g, hg⟩, rfl⟩ := hpre.exists_smul_eq d₀ d
    exact M.reachable_of_mem_monodromyGroup g hg d₀
  · rintro ⟨v₀, hreach⟩
    refine ⟨⟨d₀⟩, ⟨fun x y ↦ ?_⟩⟩
    obtain ⟨wx⟩ := hreach (M.vertexOf x); obtain ⟨wy⟩ := hreach (M.vertexOf y)
    have hwalk : ∀ {u v : M.Vertex}, M.toSimpleGraph.Walk u v →
        ∀ a b : M.D, M.vertexOf a = u → M.vertexOf b = v →
          ∃ g : M.monodromyGroup, (g : Equiv.Perm M.D) a = b := by
      intro u v w; induction w with
      | nil =>
        intro a b ha hb; obtain ⟨k, hk⟩ := M.vertexOf_eq_vertexOf_iff.mp (ha.trans hb.symm)
        exact ⟨⟨M.rot ^ k, Subgroup.zpow_mem _ M.rot_mem_monodromyGroup k⟩, hk⟩
      | @cons u z v hadj w ih =>
        intro a b ha hb; obtain ⟨_, d, rfl, rfl⟩ := (M.toSimpleGraph_adj u z).mp hadj
        obtain ⟨k, hk⟩ := M.vertexOf_eq_vertexOf_iff.mp ha
        obtain ⟨g, hg⟩ := ih (M.edgeRev d) b rfl hb
        refine ⟨g * ⟨M.edgeRev, M.edgeRev_mem_monodromyGroup⟩ *
          ⟨M.rot ^ k, Subgroup.zpow_mem _ M.rot_mem_monodromyGroup k⟩, ?_⟩
        change (g : Equiv.Perm M.D) (M.edgeRev ((M.rot ^ k) a)) = b; rw [hk, hg]
    exact hwalk (wx.reverse.append wy) x y rfl rfl

end IncidenceAndSkeleton

/-! ### Part 2: $\mathbb{F}_2$ Edge Cochains, Coboundary (Cutspace), and Boundary (Cycle Space) -/

section BinaryOperators

variable (M : RibbonGraph.{u})

private theorem zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem sum_filter_partition {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (p : α → ι) (P : α → Prop) [DecidablePred P] (g : α → ZMod 2) :
    ∑ a ∈ Finset.univ.filter P, g a =
      ∑ i : ι, ∑ a ∈ Finset.univ.filter (fun a ↦ p a = i ∧ P a), g a := by
  classical
  rw [← Finset.sum_biUnion]
  · congr 1; ext a; simp
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun a hi hj ↦
      hij ((Finset.mem_filter.mp hi).2.1.symm.trans (Finset.mem_filter.mp hj).2.1)

private theorem sum_dart_edge_fiber (g : M.D → ZMod 2) (d₀ : M.D) :
    ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.edgeOf d = M.edgeOf d₀), g d =
      g d₀ + g (M.edgeRev d₀) := by
  have hpair : Finset.univ.filter (fun d : M.D ↦ M.edgeOf d = M.edgeOf d₀) =
      {d₀, M.edgeRev d₀} := by ext d; simp [M.edgeOf_eq_edgeOf_iff]
  rw [hpair, Finset.sum_pair (M.edgeRev_ne d₀).symm]

/-- Binary ($\mathbb{F}_2$) indicator cochain of an edge subset `S : Finset M.Edge`. -/
def edgeIndicator (S : Finset M.Edge) : M.Edge → ZMod 2 := fun e ↦ if e ∈ S then 1 else 0

/-- Definitional equation for `RibbonGraph.edgeIndicator`. -/
theorem edgeIndicator_def (S : Finset M.Edge) :
    M.edgeIndicator S = fun e ↦ if e ∈ S then 1 else 0 := (rfl)

/-- Evaluation of `RibbonGraph.edgeIndicator` at an edge `e`. -/
@[simp]
theorem edgeIndicator_apply (S : Finset M.Edge) (e : M.Edge) :
    M.edgeIndicator S e = if e ∈ S then 1 else 0 := (rfl)

/-- Support finset of a binary ($\mathbb{F}_2$) edge vector `x : M.Edge → ZMod 2`. -/
def edgeSupport (x : M.Edge → ZMod 2) : Finset M.Edge := Finset.univ.filter fun e ↦ x e = 1

/-- Definitional equation for `RibbonGraph.edgeSupport`. -/
theorem edgeSupport_def (x : M.Edge → ZMod 2) :
    M.edgeSupport x = Finset.univ.filter fun e ↦ x e = 1 := (rfl)

/-- Membership in `M.edgeSupport x`. -/
@[simp]
theorem mem_edgeSupport (x : M.Edge → ZMod 2) (e : M.Edge) :
    e ∈ M.edgeSupport x ↔ x e = 1 := by simp [edgeSupport_def]

/-- Taking the support of `M.edgeIndicator S` recovers `S`. -/
@[simp]
theorem edgeSupport_edgeIndicator (S : Finset M.Edge) :
    M.edgeSupport (M.edgeIndicator S) = S := by
  ext e; simp only [mem_edgeSupport, edgeIndicator_apply]; split_ifs with he <;> simp [he]

/-- Taking the indicator of `M.edgeSupport x` recovers `x`. -/
@[simp]
theorem edgeIndicator_edgeSupport (x : M.Edge → ZMod 2) :
    M.edgeIndicator (M.edgeSupport x) = x := by
  ext e; simp only [edgeIndicator_apply, mem_edgeSupport]
  rcases zmodTwo_eq_zero_or_one (x e) with h | h <;> simp [h]

/-- Symmetric difference of edge sets corresponds to addition in `M.Edge → ZMod 2`. -/
theorem edgeIndicator_symmDiff (S T : Finset M.Edge) :
    M.edgeIndicator (S ∆ T) = M.edgeIndicator S + M.edgeIndicator T := by
  ext e; simp only [Pi.add_apply, edgeIndicator_apply, Finset.mem_symmDiff]
  by_cases hS : e ∈ S <;> by_cases hT : e ∈ T <;>
    simp only [hS, hT, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_self, and_false,
      false_and, or_self, or_true, true_or]
  · exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm
  · exact (zero_add (1 : ZMod 2)).symm
  · exact (add_zero (1 : ZMod 2)).symm
  · exact (add_zero (0 : ZMod 2)).symm

/-- `M.edgeIndicator` is injective. -/
theorem edgeIndicator_injective : Function.Injective M.edgeIndicator := fun S T h ↦ by
  simpa only [M.edgeSupport_edgeIndicator] using congrArg M.edgeSupport h

/-- The binary ($\mathbb{F}_2$) coboundary operator
`(M.Vertex → ZMod 2) →ₗ[ZMod 2] (M.Edge → ZMod 2)` sending `f` to
`M.edgeOf d ↦ f (M.vertexOf d) + f (M.vertexOf (M.edgeRev d))`. -/
def coboundary : (M.Vertex → ZMod 2) →ₗ[ZMod 2] (M.Edge → ZMod 2) where
  toFun f := Quotient.lift
    (fun d ↦ f (M.vertexOf d) + f (M.vertexOf (M.edgeRev d))) fun d₁ d₂ h ↦ by
      rcases (M.involutive_edgeRev.sameCycle_iff d₁ d₂).mp h with rfl | rfl
      · rfl
      · rw [M.edgeRev_apply_apply, add_comm]
  map_add' f g := by
    ext e; obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    change (f (M.vertexOf d) + g (M.vertexOf d)) +
        (f (M.vertexOf (M.edgeRev d)) + g (M.vertexOf (M.edgeRev d))) =
      (f (M.vertexOf d) + f (M.vertexOf (M.edgeRev d))) +
        (g (M.vertexOf d) + g (M.vertexOf (M.edgeRev d)))
    rw [add_add_add_comm]
  map_smul' c f := by
    ext e; obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    change c * f (M.vertexOf d) + c * f (M.vertexOf (M.edgeRev d)) =
      c * (f (M.vertexOf d) + f (M.vertexOf (M.edgeRev d)))
    rw [mul_add]

/-- Evaluation of `M.coboundary f` on `M.edgeOf d`. -/
@[simp, grind =]
theorem coboundary_edgeOf (f : M.Vertex → ZMod 2) (d : M.D) :
    M.coboundary f (M.edgeOf d) = f (M.vertexOf d) + f (M.vertexOf (M.edgeRev d)) := (rfl)

/-- Fundamental vertex cut (star cocycle) of a vertex `v : M.Vertex`. -/
def vertexStar (v : M.Vertex) : M.Edge → ZMod 2 := M.coboundary (Pi.single v 1)

/-- Definitional equation for `RibbonGraph.vertexStar`. -/
theorem vertexStar_def (v : M.Vertex) : M.vertexStar v = M.coboundary (Pi.single v 1) := (rfl)

/-- In a simple ribbon graph, `M.vertexStar v` is the indicator of edges incident to `v`. -/
theorem vertexStar_edgeOf_of_isSimple {M : RibbonGraph.{u}} (hM : M.IsSimple) (v : M.Vertex)
    (d : M.D) :
    M.vertexStar v (M.edgeOf d) = if M.IncidentVertexEdge v (M.edgeOf d) then 1 else 0 := by
  rw [vertexStar_def, coboundary_edgeOf]
  by_cases hinc : M.IncidentVertexEdge v (M.edgeOf d)
  · simp only [hinc, ↓reduceIte]
    obtain ⟨d', hd', hed'⟩ := hinc
    rcases M.edgeOf_eq_edgeOf_iff.mp hed' with h | h
    · subst h; have hne : M.vertexOf (M.edgeRev d') ≠ v := hd' ▸ ((M.isSimple_iff.mp hM).1 d').symm
      rw [hd']; simp [hne]
    · subst h; have hne : M.vertexOf d ≠ v := hd' ▸ (M.isSimple_iff.mp hM).1 d
      rw [hd']; simp [hne]
  · simp only [hinc, ↓reduceIte]
    have h1 : M.vertexOf d ≠ v := fun h ↦ hinc ⟨d, h, rfl⟩
    have h2 : M.vertexOf (M.edgeRev d) ≠ v := fun h ↦ hinc ⟨M.edgeRev d, h, M.edgeOf_edgeRev d⟩
    simp [h1, h2]

/-- The binary ($\mathbb{F}_2$) cut space (cocycle space) of `M`, defined as
`LinearMap.range M.coboundary`. -/
def cutSpace : Submodule (ZMod 2) (M.Edge → ZMod 2) := LinearMap.range M.coboundary

/-- Definitional equation for `RibbonGraph.cutSpace`. -/
theorem cutSpace_def : M.cutSpace = LinearMap.range M.coboundary := (rfl)

/-- Membership characterization for `RibbonGraph.cutSpace`. -/
@[simp, grind =]
theorem mem_cutSpace_iff (x : M.Edge → ZMod 2) :
    x ∈ M.cutSpace ↔ ∃ f : M.Vertex → ZMod 2, M.coboundary f = x := Iff.rfl

/-- `M.cutSpace` is spanned over $\mathbb{F}_2$ by the vertex stars `M.vertexStar v`. -/
theorem cutSpace_eq_span_vertexStar :
    M.cutSpace = Submodule.span (ZMod 2) (Set.range M.vertexStar) := by
  apply le_antisymm
  · rintro x ⟨f, rfl⟩
    have hf : f = ∑ v : M.Vertex, f v • Pi.single v (1 : ZMod 2) := by
      ext w; simp [Pi.single_apply]
    rw [hf, map_sum]
    refine Submodule.sum_mem _ fun v _ ↦ ?_
    rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨v, rfl⟩; exact ⟨Pi.single v 1, rfl⟩

/-- The binary ($\mathbb{F}_2$) boundary operator `(M.Edge → ZMod 2) →ₗ[ZMod 2] (M.Vertex → ZMod 2)`
sending `x` to `v ↦ ∑ d with M.vertexOf d = v, x (M.edgeOf d)`. -/
def boundary : (M.Edge → ZMod 2) →ₗ[ZMod 2] (M.Vertex → ZMod 2) where
  toFun x v := ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.vertexOf d = v), x (M.edgeOf d)
  map_add' x y := by ext v; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext v; simp [Finset.mul_sum]

/-- Definitional equation for `RibbonGraph.boundary`. -/
theorem boundary_def (x : M.Edge → ZMod 2) :
    M.boundary x = fun v ↦
      ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.vertexOf d = v), x (M.edgeOf d) := (rfl)

/-- Evaluation of `M.boundary x` at a vertex `v`. -/
@[simp, grind =]
theorem boundary_apply (x : M.Edge → ZMod 2) (v : M.Vertex) :
    M.boundary x v =
      ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.vertexOf d = v), x (M.edgeOf d) := (rfl)

/-- **Coboundary–boundary adjointness**:
`∑ e, M.coboundary f e * x e = ∑ v, f v * M.boundary x v`. -/
theorem sum_coboundary_mul (f : M.Vertex → ZMod 2) (x : M.Edge → ZMod 2) :
    ∑ e : M.Edge, M.coboundary f e * x e = ∑ v : M.Vertex, f v * M.boundary x v := by
  have hv : ∑ d : M.D, f (M.vertexOf d) * x (M.edgeOf d) =
      ∑ v : M.Vertex, f v * M.boundary x v := by
    have hp := sum_filter_partition M.vertexOf (fun _ : M.D ↦ True)
      (fun d ↦ f (M.vertexOf d) * x (M.edgeOf d))
    simp only [Finset.filter_true, and_true] at hp; rw [hp]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [boundary_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
  have he : ∑ d : M.D, f (M.vertexOf d) * x (M.edgeOf d) =
      ∑ e : M.Edge, M.coboundary f e * x e := by
    have hp := sum_filter_partition M.edgeOf (fun _ : M.D ↦ True)
      (fun d ↦ f (M.vertexOf d) * x (M.edgeOf d))
    simp only [Finset.filter_true, and_true] at hp; rw [hp]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    obtain ⟨d₀, rfl⟩ := M.edgeOf_surjective e
    rw [M.sum_dart_edge_fiber _ d₀, M.edgeOf_edgeRev, coboundary_edgeOf, add_mul]
  exact he.symm.trans hv

/-- The binary ($\mathbb{F}_2$) cycle space of `M`, defined as `LinearMap.ker M.boundary`. -/
def cycleSpace : Submodule (ZMod 2) (M.Edge → ZMod 2) := LinearMap.ker M.boundary

/-- Definitional equation for `RibbonGraph.cycleSpace`. -/
theorem cycleSpace_def : M.cycleSpace = LinearMap.ker M.boundary := (rfl)

/-- Membership characterization for `RibbonGraph.cycleSpace`. -/
@[simp, grind =]
theorem mem_cycleSpace_iff (x : M.Edge → ZMod 2) : x ∈ M.cycleSpace ↔ M.boundary x = 0 := Iff.rfl

/-- An edge cochain `x` lies in `M.cycleSpace` if and only if every vertex is incident to an even
number of darts in `M.edgeSupport x`. -/
theorem mem_cycleSpace_iff_even_darts (x : M.Edge → ZMod 2) :
    x ∈ M.cycleSpace ↔
      ∀ v : M.Vertex,
        Even (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v ∧ x (M.edgeOf d) = 1).card := by
  rw [mem_cycleSpace_iff, funext_iff]
  refine forall_congr' fun v ↦ ?_
  have hsum : M.boundary x v =
      ((Finset.univ.filter
        fun d : M.D ↦ M.vertexOf d = v ∧ x (M.edgeOf d) = 1).card : ZMod 2) := by
    rw [boundary_apply, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hv : M.vertexOf d = v
    · rcases zmodTwo_eq_zero_or_one (x (M.edgeOf d)) with h | h <;> simp [hv, h]
    · simp [hv]
  rw [hsum, Pi.zero_apply, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- Fundamental binary face boundary cycle of a face `f : M.Face`, defined as the dual vertex star
`M.dual.vertexStar f`. -/
noncomputable def binaryFaceBoundary (f : M.Face) : M.Edge → ZMod 2 := M.dual.vertexStar f

/-- Definitional equation for `RibbonGraph.binaryFaceBoundary`. -/
theorem binaryFaceBoundary_def (f : M.Face) : M.binaryFaceBoundary f = M.dual.vertexStar f := (rfl)

/-- The dual binary face boundary of `M.dualFaceEquivVertex.symm v` equals `M.vertexStar v`. -/
theorem binaryFaceBoundary_dual_symm_eq_vertexStar (v : M.Vertex) :
    M.dual.binaryFaceBoundary (M.dualFaceEquivVertex.symm v) = M.vertexStar v := by
  ext e; obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
  let w : M.dual.dual.Vertex := M.dualFaceEquivVertex.symm v
  let dd : M.dual.dual.D := d
  have h1 : M.dual.dual.vertexOf dd = w ↔ M.vertexOf (M.edgeRev d) = v := by
    change M.dual.faceOf d = M.dualFaceEquivVertex.symm v ↔ M.vertexOf (M.edgeRev d) = v
    rw [← M.dualFaceEquivVertex_faceOf d]; exact M.dualFaceEquivVertex.eq_symm_apply
  have h2 : M.dual.dual.vertexOf (M.dual.dual.edgeRev dd) = w ↔ M.vertexOf d = v := by
    have h : M.dualFaceEquivVertex (M.dual.faceOf (M.edgeRev d)) = M.vertexOf d := by
      rw [M.dualFaceEquivVertex_faceOf, M.edgeRev_apply_apply]
    change M.dual.faceOf (M.edgeRev d) = M.dualFaceEquivVertex.symm v ↔ M.vertexOf d = v
    rw [← h]; exact M.dualFaceEquivVertex.eq_symm_apply
  have hL : M.dual.binaryFaceBoundary (M.dualFaceEquivVertex.symm v) (M.edgeOf d) =
      M.dual.dual.coboundary (Pi.single w 1) (M.dual.dual.edgeOf dd) := rfl
  rw [hL, M.dual.dual.coboundary_edgeOf, vertexStar_def, coboundary_edgeOf]
  simp only [Pi.single_apply, h1, h2, add_comm]

end BinaryOperators

/-! ### Part 3: Planar Cut–Cycle Duality -/

section PlanarDuality

variable (M : RibbonGraph.{u})

/-- For every ribbon graph `M`, the binary cut space `M.cutSpace` is contained in the dual cycle
space `M.dual.cycleSpace`. -/
theorem cutSpace_le_dual_cycleSpace : M.cutSpace ≤ M.dual.cycleSpace := by
  rintro _ ⟨f, rfl⟩
  have h : ∀ q : M.Face,
      ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = q),
        M.coboundary f (M.edgeOf d) = 0 := by
    intro q
    have hbij :
        ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = q), f (M.vertexOf (M.edgeRev d)) =
        ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = q), f (M.vertexOf d) := by
      refine Finset.sum_bij (fun d _ ↦ M.facePerm d) ?_
        (fun _ _ _ _ h ↦ M.facePerm.injective h) ?_ ?_
      · intro d hd; rw [Finset.mem_filter] at hd ⊢
        exact ⟨Finset.mem_univ _, (M.faceOf_facePerm d).trans hd.2⟩
      · intro d hd; rw [Finset.mem_filter] at hd
        have hperm : M.facePerm (M.facePerm⁻¹ d) = d := by
          change (M.facePerm * M.facePerm⁻¹) d = d; rw [mul_inv_cancel, Equiv.Perm.one_apply]
        have hf : M.faceOf (M.facePerm⁻¹ d) = q := by
          rw [← M.faceOf_facePerm (M.facePerm⁻¹ d), hperm, hd.2]
        exact ⟨M.facePerm⁻¹ d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, hperm⟩
      · intro d _
        have hfp : M.facePerm d = M.rot⁻¹ (M.edgeRev d) := by simp [M.facePerm_def]
        have hrot : M.rot (M.rot⁻¹ (M.edgeRev d)) = M.edgeRev d := by
          change (M.rot * M.rot⁻¹) (M.edgeRev d) = M.edgeRev d
          rw [mul_inv_cancel, Equiv.Perm.one_apply]
        rw [hfp, ← M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d)), hrot]
    simp only [coboundary_edgeOf, Finset.sum_add_distrib, hbij]
    exact CharTwo.add_self_eq_zero _
  change M.dual.boundary (M.coboundary f) = 0; ext q; exact h q

private theorem dual_dual_boundary_apply (x : M.Edge → ZMod 2) (d₀ : M.D) :
    M.dual.dual.boundary x (M.dual.dual.vertexOf d₀) =
      M.boundary x (M.vertexOf (M.edgeRev d₀)) := by
  change ∑ d ∈ Finset.univ.filter
      (fun d : M.dual.dual.D ↦ M.dual.dual.vertexOf d = M.dual.dual.vertexOf d₀),
      x (M.dual.dual.edgeOf d) =
    ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.vertexOf d = M.vertexOf (M.edgeRev d₀)),
      x (M.edgeOf d)
  refine Finset.sum_bij (fun d _ ↦ M.edgeRev (d : M.D))
    ?_ (fun _ _ _ _ h ↦ M.edgeRev.injective h) ?_ ?_
  · intro d hd; rw [Finset.mem_filter] at hd ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    have h' := congrArg M.dualFaceEquivVertex hd.2
    change M.dualFaceEquivVertex (M.dual.faceOf (d : M.D)) =
      M.dualFaceEquivVertex (M.dual.faceOf d₀) at h'
    rwa [M.dualFaceEquivVertex_faceOf (d : M.D), M.dualFaceEquivVertex_faceOf d₀] at h'
  · intro d hd; rw [Finset.mem_filter] at hd
    refine ⟨(M.edgeRev d : M.dual.dual.D), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      M.edgeRev_apply_apply d⟩
    apply M.dualFaceEquivVertex.injective
    change M.dualFaceEquivVertex (M.dual.faceOf (M.edgeRev d)) =
      M.dualFaceEquivVertex (M.dual.faceOf d₀)
    rw [M.dualFaceEquivVertex_faceOf (M.edgeRev d), M.dualFaceEquivVertex_faceOf d₀,
      M.edgeRev_apply_apply, hd.2]
  · intro d _; change x (M.edgeOf (d : M.D)) = x (M.edgeOf (M.edgeRev (d : M.D)))
    exact congrArg x (M.edgeOf_edgeRev (d : M.D)).symm

private theorem dual_dual_cycleSpace : M.dual.dual.cycleSpace = M.cycleSpace := by
  ext x; change M.dual.dual.boundary x = 0 ↔ M.boundary x = 0; rw [funext_iff, funext_iff]
  constructor
  · intro h v; obtain ⟨d₀, rfl⟩ := M.vertexOf_surjective v
    have h1 := h (M.dual.dual.vertexOf (M.edgeRev d₀))
    rw [M.dual_dual_boundary_apply x (M.edgeRev d₀), M.edgeRev_apply_apply] at h1; exact h1
  · intro h v; obtain ⟨d₀, rfl⟩ := M.dual.dual.vertexOf_surjective v
    rw [M.dual_dual_boundary_apply x d₀]; exact h (M.vertexOf (M.edgeRev d₀))

/-- Every binary face boundary cycle `M.binaryFaceBoundary f` belongs to `M.cycleSpace`. -/
theorem binaryFaceBoundary_mem_cycleSpace (f : M.Face) : M.binaryFaceBoundary f ∈ M.cycleSpace := by
  rw [← M.dual_dual_cycleSpace]; exact M.dual.cutSpace_le_dual_cycleSpace ⟨Pi.single f 1, rfl⟩

/-- Every vertex star `M.vertexStar v` belongs to `M.dual.cycleSpace`. -/
theorem vertexStar_mem_dual_cycleSpace (v : M.Vertex) : M.vertexStar v ∈ M.dual.cycleSpace :=
  M.cutSpace_le_dual_cycleSpace ⟨Pi.single v 1, rfl⟩

private theorem ker_coboundary_eq_range_const (hM : M.IsConnected) :
    LinearMap.ker M.coboundary =
      LinearMap.range
        (LinearMap.pi fun _ : M.Vertex ↦ (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) := by
  obtain ⟨⟨d₀⟩, hpre⟩ := M.isConnected_iff.mp hM
  apply le_antisymm
  · intro f hf; rw [LinearMap.mem_ker] at hf
    have hedge : ∀ d : M.D, f (M.vertexOf (M.edgeRev d)) = f (M.vertexOf d) := fun d ↦ by
      have h0 : M.coboundary f (M.edgeOf d) = 0 := congrFun hf (M.edgeOf d)
      rw [coboundary_edgeOf] at h0; exact (CharTwo.add_eq_zero.mp h0).symm
    let H : Subgroup (Equiv.Perm M.D) :=
      { carrier := {σ | ∀ d : M.D, f (M.vertexOf (σ d)) = f (M.vertexOf d)}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {σ₁ σ₂} h₁ h₂ d ↦ (h₁ (σ₂ d)).trans (h₂ d)
        inv_mem' := fun {σ} h d ↦ (h (σ⁻¹ d)).symm.trans (by simp) }
    have hle : M.monodromyGroup ≤ H := by
      rw [M.monodromyGroup_def, Subgroup.closure_le]
      intro ρ hρ d; rcases hρ with rfl | rfl
      · rw [M.vertexOf_rot]
      · exact hedge d
    refine ⟨f (M.vertexOf d₀), ?_⟩
    ext v; obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
    obtain ⟨g, rfl⟩ := hpre.exists_smul_eq d₀ d; exact (hle g.2 d₀).symm
  · rintro _ ⟨c, rfl⟩; rw [LinearMap.mem_ker]
    ext e; obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    rw [coboundary_edgeOf, Pi.zero_apply]; exact CharTwo.add_self_eq_zero c

private theorem finrank_ker_coboundary (hM : M.IsConnected) :
    Module.finrank (ZMod 2) (LinearMap.ker M.coboundary) = 1 := by
  rw [M.ker_coboundary_eq_range_const hM]
  obtain ⟨⟨d₀⟩, _⟩ := M.isConnected_iff.mp hM
  have hinj : Function.Injective
      (LinearMap.pi fun _ : M.Vertex ↦ (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) :=
    fun _ _ h ↦ congrFun h (M.vertexOf d₀)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]

/-- **Cut-space dimension formula**: for any connected ribbon graph `M`,
`dim_{𝔽₂} cutSpace(M) + 1 = |V(M)|`. -/
theorem finrank_cutSpace (hM : M.IsConnected) :
    Module.finrank (ZMod 2) M.cutSpace + 1 = M.vertexCount := by
  have hrk := LinearMap.finrank_range_add_finrank_ker M.coboundary
  rw [← cutSpace_def, M.finrank_ker_coboundary hM, Module.finrank_fintype_fun_eq_card,
    ← M.vertexCount_def] at hrk
  exact hrk

private noncomputable def incidenceMatrix : Matrix M.Edge M.Vertex (ZMod 2) :=
  Matrix.of fun e v ↦
    ∑ _d ∈ Finset.univ.filter (fun d : M.D ↦ M.edgeOf d = e ∧ M.vertexOf d = v), (1 : ZMod 2)

private theorem mulVecLin_incidenceMatrix :
    M.incidenceMatrix.mulVecLin = M.coboundary := by
  refine LinearMap.ext fun f ↦ funext fun e ↦ ?_
  change (M.incidenceMatrix *ᵥ f) e = M.coboundary f e
  simp only [Matrix.mulVec, dotProduct, incidenceMatrix, Matrix.of_apply, Finset.sum_mul, one_mul]
  have hp :
      ∑ v : M.Vertex,
        ∑ _d ∈ Finset.univ.filter (fun d : M.D ↦ M.edgeOf d = e ∧ M.vertexOf d = v), f v =
      ∑ v : M.Vertex,
        ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.vertexOf d = v ∧ M.edgeOf d = e),
          f (M.vertexOf d) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hfilt :
        Finset.univ.filter (fun d : M.D ↦ M.edgeOf d = e ∧ M.vertexOf d = v) =
        Finset.univ.filter (fun d : M.D ↦ M.vertexOf d = v ∧ M.edgeOf d = e) := by
      ext d; simp [and_comm]
    rw [hfilt]; exact Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2.1]
  rw [hp, ← sum_filter_partition M.vertexOf (fun d : M.D ↦ M.edgeOf d = e)
    (fun d ↦ f (M.vertexOf d))]
  obtain ⟨d₀, rfl⟩ := M.edgeOf_surjective e
  rw [M.sum_dart_edge_fiber (fun d ↦ f (M.vertexOf d)) d₀, coboundary_edgeOf]

private theorem mulVecLin_transpose_incidenceMatrix :
    M.incidenceMatrixᵀ.mulVecLin = M.boundary := by
  refine LinearMap.ext fun x ↦ funext fun v ↦ ?_
  change (M.incidenceMatrixᵀ *ᵥ x) v = M.boundary x v
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatrix, Matrix.of_apply,
    Finset.sum_mul, one_mul]
  have hp :
      ∑ e : M.Edge,
        ∑ _d ∈ Finset.univ.filter (fun d : M.D ↦ M.edgeOf d = e ∧ M.vertexOf d = v), x e =
      ∑ e : M.Edge,
        ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.edgeOf d = e ∧ M.vertexOf d = v),
          x (M.edgeOf d) :=
    Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2.1]
  rw [hp, ← sum_filter_partition M.edgeOf (fun d : M.D ↦ M.vertexOf d = v)
    (fun d ↦ x (M.edgeOf d)), boundary_apply]

/-- **Cycle-space dimension formula**: for any connected ribbon graph `M`,
`dim_{𝔽₂} cycleSpace(M) + |V(M)| = |E(M)| + 1`. -/
theorem finrank_cycleSpace (hM : M.IsConnected) :
    Module.finrank (ZMod 2) M.cycleSpace + M.vertexCount = M.edgeCount + 1 := by
  have hrange : Module.finrank (ZMod 2) (LinearMap.range M.boundary) =
      Module.finrank (ZMod 2) M.cutSpace := by
    rw [← M.mulVecLin_transpose_incidenceMatrix, ← Matrix.rank, Matrix.rank_transpose,
      Matrix.rank, M.mulVecLin_incidenceMatrix, ← M.cutSpace_def]
  have hrk := LinearMap.finrank_range_add_finrank_ker M.boundary
  rw [hrange, ← M.cycleSpace_def, Module.finrank_fintype_fun_eq_card, ← M.edgeCount_def] at hrk
  have hcut := M.finrank_cutSpace hM; omega

/-- **Planar cut–cycle duality**: for any planar ribbon graph `M`,
`M.cutSpace = M.dual.cycleSpace`. -/
theorem cutSpace_eq_dual_cycleSpace (hP : M.IsPlanar) :
    M.cutSpace = M.dual.cycleSpace := by
  obtain ⟨hconn, hχ⟩ := M.isPlanar_iff_eulerChar_eq_two.mp hP
  have hcut := M.finrank_cutSpace hconn
  let dualCyc : Submodule (ZMod 2) (M.Edge → ZMod 2) := M.dual.cycleSpace
  have hcyc : Module.finrank (ZMod 2) dualCyc + M.faceCount = M.edgeCount + 1 := by
    have h := M.dual.finrank_cycleSpace (M.isConnected_dual_iff.mpr hconn)
    rw [M.vertexCount_dual, M.edgeCount_dual] at h; exact h
  have heuler : (M.vertexCount : ℤ) - M.edgeCount + M.faceCount = 2 := by
    rw [← M.eulerChar_def, hχ]
  have hcutZ : (Module.finrank (ZMod 2) M.cutSpace : ℤ) + 1 = M.vertexCount := by
    exact_mod_cast hcut
  have hcycZ : (Module.finrank (ZMod 2) dualCyc : ℤ) + M.faceCount = M.edgeCount + 1 := by
    exact_mod_cast hcyc
  have hfin : Module.finrank (ZMod 2) M.cutSpace = Module.finrank (ZMod 2) dualCyc := by omega
  exact Submodule.eq_of_le_of_finrank_eq
    (M.cutSpace_le_dual_cycleSpace : M.cutSpace ≤ dualCyc) hfin

/-- **Planar cycle–cut duality**: for any planar ribbon graph `M`,
`M.cycleSpace = M.dual.cutSpace`. -/
theorem cycleSpace_eq_dual_cutSpace (hP : M.IsPlanar) :
    M.cycleSpace = M.dual.cutSpace := by
  rw [← M.dual_dual_cycleSpace]
  exact (M.dual.cutSpace_eq_dual_cycleSpace (M.isPlanar_dual_iff.mpr hP)).symm

/-- Bundled $\mathbb{F}_2$-linear equivalence `M.cutSpace ≃ₗ[ZMod 2] M.dual.cycleSpace` for a
planar ribbon graph `M`. -/
noncomputable def cutSpaceEquivDualCycleSpace (hP : M.IsPlanar) :
    M.cutSpace ≃ₗ[ZMod 2] M.dual.cycleSpace :=
  LinearEquiv.ofEq M.cutSpace M.dual.cycleSpace (M.cutSpace_eq_dual_cycleSpace hP)

/-- Underlying edge vector of `M.cutSpaceEquivDualCycleSpace hP x`. -/
@[simp]
theorem cutSpaceEquivDualCycleSpace_apply (hP : M.IsPlanar) (x : M.cutSpace) :
    (M.cutSpaceEquivDualCycleSpace hP x).1 = x.1 := (rfl)

/-- Bundled $\mathbb{F}_2$-linear equivalence `M.cycleSpace ≃ₗ[ZMod 2] M.dual.cutSpace` for a
planar ribbon graph `M`. -/
noncomputable def cycleSpaceEquivDualCutSpace (hP : M.IsPlanar) :
    M.cycleSpace ≃ₗ[ZMod 2] M.dual.cutSpace :=
  LinearEquiv.ofEq M.cycleSpace M.dual.cutSpace (M.cycleSpace_eq_dual_cutSpace hP)

/-- Underlying edge vector of `M.cycleSpaceEquivDualCutSpace hP x`. -/
@[simp]
theorem cycleSpaceEquivDualCutSpace_apply (hP : M.IsPlanar) (x : M.cycleSpace) :
    (M.cycleSpaceEquivDualCutSpace hP x).1 = x.1 := (rfl)

end PlanarDuality

/-! ### Part 4: Bridge-Free Subgraphs, Cutsets of Partitions, and Planar Bijections -/

section BridgeFreeAndPartitions

variable (M : RibbonGraph.{u})

/-- Vertex adjacency in the edge-induced subgraph `S : Finset M.Edge`. -/
def EdgeSubgraphAdj (S : Finset M.Edge) (u v : M.Vertex) : Prop :=
  ∃ d : M.D, M.edgeOf d ∈ S ∧ M.vertexOf d = u ∧ M.vertexOf (M.edgeRev d) = v

/-- Definitional equation for `RibbonGraph.EdgeSubgraphAdj`. -/
theorem edgeSubgraphAdj_def (S : Finset M.Edge) (u v : M.Vertex) :
    M.EdgeSubgraphAdj S u v =
      (∃ d : M.D, M.edgeOf d ∈ S ∧ M.vertexOf d = u ∧ M.vertexOf (M.edgeRev d) = v) := (rfl)

/-- Characterization of `RibbonGraph.EdgeSubgraphAdj`. -/
@[simp, grind =] theorem edgeSubgraphAdj_iff (S : Finset M.Edge) (u v : M.Vertex) :
    M.EdgeSubgraphAdj S u v ↔
      ∃ d : M.D, M.edgeOf d ∈ S ∧ M.vertexOf d = u ∧ M.vertexOf (M.edgeRev d) = v := Iff.rfl

private theorem edgeSubgraphAdj_symm {S : Finset M.Edge} {u v : M.Vertex}
    (h : M.EdgeSubgraphAdj S u v) : M.EdgeSubgraphAdj S v u := by
  obtain ⟨d, hd, rfl, rfl⟩ := h
  exact ⟨M.edgeRev d, by rwa [M.edgeOf_edgeRev], rfl, by rw [M.edgeRev_apply_apply]⟩

private theorem edgeSubgraphAdj_mono {S T : Finset M.Edge} (hST : S ⊆ T) {u v : M.Vertex}
    (h : M.EdgeSubgraphAdj S u v) : M.EdgeSubgraphAdj T u v := by
  obtain ⟨d, hd, hu, hv⟩ := h; exact ⟨d, hST hd, hu, hv⟩

/-- Vertex reachability in the edge-induced subgraph `S : Finset M.Edge`. -/
def EdgeSubgraphReachable (S : Finset M.Edge) : M.Vertex → M.Vertex → Prop :=
  Relation.ReflTransGen (M.EdgeSubgraphAdj S)

/-- Definitional equation for `RibbonGraph.EdgeSubgraphReachable`. -/
theorem edgeSubgraphReachable_def (S : Finset M.Edge) (u v : M.Vertex) :
    M.EdgeSubgraphReachable S u v = Relation.ReflTransGen (M.EdgeSubgraphAdj S) u v := (rfl)

/-- Characterization of `RibbonGraph.EdgeSubgraphReachable`. -/
@[simp, grind =] theorem edgeSubgraphReachable_iff (S : Finset M.Edge) (u v : M.Vertex) :
    M.EdgeSubgraphReachable S u v ↔ Relation.ReflTransGen (M.EdgeSubgraphAdj S) u v := Iff.rfl

private theorem edgeSubgraphReachable_symm {S : Finset M.Edge} {u v : M.Vertex}
    (h : M.EdgeSubgraphReachable S u v) : M.EdgeSubgraphReachable S v u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head hadj _ ih => exact ih.tail (M.edgeSubgraphAdj_symm hadj)

private theorem edgeSubgraphReachable_mono {S T : Finset M.Edge} (hST : S ⊆ T) {u v : M.Vertex}
    (h : M.EdgeSubgraphReachable S u v) : M.EdgeSubgraphReachable T u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih => exact ih.tail (M.edgeSubgraphAdj_mono hST hadj)

/-- An edge subset `S : Finset M.Edge` is **bridge-free** when removing any edge `e ∈ S` leaves its
two endpoints connected in `S.erase e`. -/
def IsBridgeFree (S : Finset M.Edge) : Prop :=
  ∀ e ∈ S, ∀ d : M.D, M.edgeOf d = e →
    M.EdgeSubgraphReachable (S.erase e) (M.vertexOf d) (M.vertexOf (M.edgeRev d))

/-- Definitional equation for `RibbonGraph.IsBridgeFree`. -/
theorem isBridgeFree_def (S : Finset M.Edge) :
    M.IsBridgeFree S =
      (∀ e ∈ S, ∀ d : M.D, M.edgeOf d = e →
        M.EdgeSubgraphReachable (S.erase e) (M.vertexOf d) (M.vertexOf (M.edgeRev d))) := (rfl)

/-- Characterization of `RibbonGraph.IsBridgeFree`. -/
@[simp, grind =] theorem isBridgeFree_iff (S : Finset M.Edge) :
    M.IsBridgeFree S ↔
      ∀ e ∈ S, ∀ d : M.D, M.edgeOf d = e →
        M.EdgeSubgraphReachable (S.erase e) (M.vertexOf d) (M.vertexOf (M.edgeRev d)) := Iff.rfl

/-- The empty edge set is bridge-free. -/
theorem isBridgeFree_empty : M.IsBridgeFree ∅ :=
  fun e he ↦ (Finset.notMem_empty e he).elim

/-- Bridge-freeness is closed under union of edge subsets. -/
theorem IsBridgeFree.union {M : RibbonGraph.{u}} {S T : Finset M.Edge}
    (hS : M.IsBridgeFree S) (hT : M.IsBridgeFree T) : M.IsBridgeFree (S ∪ T) := by
  intro e he d hd
  rcases Finset.mem_union.mp he with heS | heT
  · exact M.edgeSubgraphReachable_mono
      (Finset.erase_subset_erase e Finset.subset_union_left) (hS e heS d hd)
  · exact M.edgeSubgraphReachable_mono
      (Finset.erase_subset_erase e Finset.subset_union_right) (hT e heT d hd)

/-- The support of any cycle `x ∈ M.cycleSpace` is bridge-free. -/
theorem isBridgeFree_edgeSupport_of_mem_cycleSpace {M : RibbonGraph.{u}}
    {x : M.Edge → ZMod 2} (hx : x ∈ M.cycleSpace) :
    M.IsBridgeFree (M.edgeSupport x) := by
  classical
  intro e he d₀ hd₀; by_contra hnreach
  set S' := (M.edgeSupport x).erase e
  set U : Finset M.Vertex :=
    Finset.univ.filter fun v ↦ M.EdgeSubgraphReachable S' (M.vertexOf d₀) v
  have hU_even :
      Even (Finset.univ.filter fun d : M.D ↦ M.vertexOf d ∈ U ∧ x (M.edgeOf d) = 1).card := by
    have hp :
        Finset.univ.filter (fun d : M.D ↦ M.vertexOf d ∈ U ∧ x (M.edgeOf d) = 1) =
        U.biUnion
          (fun v ↦ Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v ∧ x (M.edgeOf d) = 1) := by
      ext d; simp [and_comm]
    rw [hp, Finset.card_biUnion]
    · exact Finset.even_sum _ fun v _ ↦ by simpa using (M.mem_cycleSpace_iff_even_darts x).mp hx v
    · intro u _ v _ huv
      exact Finset.disjoint_left.mpr fun d hu hv ↦
        huv ((Finset.mem_filter.mp hu).2.1.symm.trans (Finset.mem_filter.mp hv).2.1)
  have hE_part :
      Finset.univ.filter (fun d : M.D ↦ M.vertexOf d ∈ U ∧ x (M.edgeOf d) = 1) =
      (M.edgeSupport x).biUnion
        (fun e' ↦ Finset.univ.filter fun d : M.D ↦ M.edgeOf d = e' ∧ M.vertexOf d ∈ U) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_edgeSupport]
    exact ⟨fun ⟨hu, hx1⟩ ↦ ⟨M.edgeOf d, hx1, rfl, hu⟩, fun ⟨_, he', hed, hu⟩ ↦ ⟨hu, hed ▸ he'⟩⟩
  have hE_disj :
      Set.PairwiseDisjoint (M.edgeSupport x : Set M.Edge)
        (fun e' ↦ Finset.univ.filter fun d : M.D ↦ M.edgeOf d = e' ∧ M.vertexOf d ∈ U) := by
    intro e₁ _ e₂ _ hne
    exact Finset.disjoint_left.mpr fun d h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
  have hu0 : M.vertexOf d₀ ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hw0 : M.vertexOf (M.edgeRev d₀) ∉ U := fun hmem ↦ hnreach (Finset.mem_filter.mp hmem).2
  have hcard_e :
      (Finset.univ.filter fun d : M.D ↦ M.edgeOf d = e ∧ M.vertexOf d ∈ U).card = 1 := by
    have hfilt :
        (Finset.univ.filter fun d : M.D ↦ M.edgeOf d = e ∧ M.vertexOf d ∈ U) = {d₀} := by
      ext d; rw [Finset.mem_filter, Finset.mem_singleton, ← hd₀, M.edgeOf_eq_edgeOf_iff]
      constructor
      · rintro ⟨_, rfl | rfl, hu⟩; exacts [rfl, (hw0 hu).elim]
      · rintro rfl; exact ⟨Finset.mem_univ _, Or.inl rfl, hu0⟩
    rw [hfilt, Finset.card_singleton]
  have hcard_ne : ∀ e' ∈ (M.edgeSupport x).erase e,
      Even (Finset.univ.filter fun d : M.D ↦ M.edgeOf d = e' ∧ M.vertexOf d ∈ U).card := by
    intro e' he'; obtain ⟨d₁, rfl⟩ := M.edgeOf_surjective e'
    have hadj : M.EdgeSubgraphAdj S' (M.vertexOf d₁) (M.vertexOf (M.edgeRev d₁)) :=
      ⟨d₁, he', rfl, rfl⟩
    have hiff : M.vertexOf d₁ ∈ U ↔ M.vertexOf (M.edgeRev d₁) ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.tail hadj, fun h ↦ h.tail (M.edgeSubgraphAdj_symm hadj)⟩
    by_cases hd1 : M.vertexOf d₁ ∈ U
    · have hfilt :
          (Finset.univ.filter fun d : M.D ↦ M.edgeOf d = M.edgeOf d₁ ∧ M.vertexOf d ∈ U) =
          {d₁, M.edgeRev d₁} := by
        ext d
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, M.edgeOf_eq_edgeOf_iff]
        exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ h.elim (fun heq ↦ ⟨Finset.mem_univ _, Or.inl heq,
          heq ▸ hd1⟩) (fun heq ↦ ⟨Finset.mem_univ _, Or.inr heq, heq ▸ hiff.mp hd1⟩)⟩
      rw [hfilt, Finset.card_pair (M.edgeRev_ne d₁).symm]; exact even_two
    · have hfilt :
          (Finset.univ.filter fun d : M.D ↦ M.edgeOf d = M.edgeOf d₁ ∧ M.vertexOf d ∈ U) = ∅ := by
        ext d; rw [Finset.mem_filter, M.edgeOf_eq_edgeOf_iff]
        simp only [Finset.notMem_empty, iff_false, not_and]
        exact fun _ h hu ↦ h.elim (fun heq ↦ hd1 (heq ▸ hu)) (fun heq ↦ hd1 (hiff.mpr (heq ▸ hu)))
      rw [hfilt, Finset.card_empty]; exact Even.zero
  have hrest_even := Finset.even_sum _ hcard_ne
  rw [hE_part, Finset.card_biUnion hE_disj, ← Finset.add_sum_erase _ _ he, hcard_e] at hU_even
  obtain ⟨m, hm⟩ := hU_even; obtain ⟨k, hk⟩ := hrest_even; omega

private theorem boundary_edgeIndicator_singleton (d : M.D) :
    M.boundary (M.edgeIndicator {M.edgeOf d}) =
      Pi.single (M.vertexOf d) (1 : ZMod 2) + Pi.single (M.vertexOf (M.edgeRev d)) 1 := by
  ext v; rw [boundary_apply, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  have hsum :
      ∑ d' ∈ Finset.univ.filter (fun d' : M.D ↦ M.vertexOf d' = v),
        M.edgeIndicator {M.edgeOf d} (M.edgeOf d') =
      ∑ d' ∈ Finset.univ.filter (fun d' : M.D ↦ M.edgeOf d' = M.edgeOf d),
        if M.vertexOf d' = v then (1 : ZMod 2) else 0 := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    simp only [edgeIndicator_apply, Finset.mem_singleton]
    by_cases hv : M.vertexOf d' = v <;> by_cases he : M.edgeOf d' = M.edgeOf d <;> simp [hv, he]
  rw [hsum, M.sum_dart_edge_fiber (fun d' ↦ if M.vertexOf d' = v then (1 : ZMod 2) else 0) d]
  simp only [eq_comm]

private theorem exists_chain_of_edgeSubgraphReachable {S : Finset M.Edge} {u v : M.Vertex}
    (h : M.EdgeSubgraphReachable S u v) :
    ∃ y : M.Edge → ZMod 2,
      M.edgeSupport y ⊆ S ∧ M.boundary y = Pi.single u (1 : ZMod 2) + Pi.single v 1 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨0, ?_, ?_⟩
    · intro e he; simp at he
    · ext w; simp [CharTwo.add_self_eq_zero]
  | @head a b hadj _ ih =>
    obtain ⟨d, hdS, rfl, rfl⟩ := hadj; obtain ⟨y, hyS, hyb⟩ := ih
    refine ⟨M.edgeIndicator {M.edgeOf d} + y, ?_, ?_⟩
    · intro e he
      rw [← M.edgeIndicator_edgeSupport y, ← M.edgeIndicator_symmDiff,
        M.edgeSupport_edgeIndicator, Finset.mem_symmDiff] at he
      rcases he with ⟨he1, _⟩ | ⟨he2, _⟩
      · rw [Finset.mem_singleton.mp he1]; exact hdS
      · exact hyS he2
    · rw [map_add, M.boundary_edgeIndicator_singleton d, hyb]
      ext w; simp only [Pi.add_apply, Pi.single_apply]
      have h11 : ∀ p q : ZMod 2, (p + 1) + (1 + q) = p + q := fun p q ↦ by
        rcases zmodTwo_eq_zero_or_one p with rfl | rfl <;>
          rcases zmodTwo_eq_zero_or_one q with rfl | rfl <;> rfl
      by_cases hbw : w = M.vertexOf (M.edgeRev d)
      · subst hbw; simp only [↓reduceIte]; exact h11 _ _
      · simp only [hbw, ↓reduceIte, add_zero, zero_add]

/-- An edge subset `S` is bridge-free if and only if every edge `e ∈ S` belongs to the support of
some cycle `x ∈ M.cycleSpace` contained in `S`. -/
theorem isBridgeFree_iff_forall_exists_mem_cycleSpace (S : Finset M.Edge) :
    M.IsBridgeFree S ↔
      ∀ e ∈ S, ∃ x ∈ M.cycleSpace, e ∈ M.edgeSupport x ∧ M.edgeSupport x ⊆ S := by
  constructor
  · intro hS e he; obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    obtain ⟨y, hyS, hyb⟩ := M.exists_chain_of_edgeSubgraphReachable (hS (M.edgeOf d) he d rfl)
    refine ⟨M.edgeIndicator {M.edgeOf d} + y, ?_, ?_, ?_⟩
    · rw [mem_cycleSpace_iff, map_add, M.boundary_edgeIndicator_singleton d, hyb]
      ext v; simp [CharTwo.add_self_eq_zero]
    · rw [← M.edgeIndicator_edgeSupport y, ← M.edgeIndicator_symmDiff,
        M.edgeSupport_edgeIndicator, Finset.mem_symmDiff]
      exact Or.inl ⟨Finset.mem_singleton_self _, fun hmem ↦ (Finset.mem_erase.mp (hyS hmem)).1 rfl⟩
    · rw [← M.edgeIndicator_edgeSupport y, ← M.edgeIndicator_symmDiff,
        M.edgeSupport_edgeIndicator]
      intro e' he'; rcases Finset.mem_symmDiff.mp he' with ⟨he1, _⟩ | ⟨he2, _⟩
      · rw [Finset.mem_singleton.mp he1]; exact he
      · exact Finset.erase_subset _ _ (hyS he2)
  · rintro h e he d hd; obtain ⟨x, hx, hex, hxS⟩ := h e he
    exact M.edgeSubgraphReachable_mono (Finset.erase_subset_erase e hxS)
      (isBridgeFree_edgeSupport_of_mem_cycleSpace hx e hex d hd)

/-- Cutset of a vertex partition `P : Setoid M.Vertex`: the finset of edges whose two endpoints lie
in distinct equivalence classes of `P`. -/
def cutFinset (P : Setoid M.Vertex) [DecidableRel P.r] : Finset M.Edge :=
  Finset.univ.filter fun e ↦
    ∃ d : M.D, M.edgeOf d = e ∧ ¬ P (M.vertexOf d) (M.vertexOf (M.edgeRev d))

/-- Definitional equation for `RibbonGraph.cutFinset`. -/
theorem cutFinset_def (P : Setoid M.Vertex) [DecidableRel P.r] :
    M.cutFinset P = Finset.univ.filter fun e ↦
      ∃ d : M.D, M.edgeOf d = e ∧ ¬ P (M.vertexOf d) (M.vertexOf (M.edgeRev d)) := (rfl)

/-- Membership in `M.cutFinset P`. -/
@[simp]
theorem mem_cutFinset_iff (P : Setoid M.Vertex) [DecidableRel P.r] (e : M.Edge) :
    e ∈ M.cutFinset P ↔
      ∃ d : M.D, M.edgeOf d = e ∧ ¬ P (M.vertexOf d) (M.vertexOf (M.edgeRev d)) := by
  simp [cutFinset_def]

private theorem cutFinset_congr_decidable (P : Setoid M.Vertex) (dec₁ dec₂ : DecidableRel P.r) :
    @M.cutFinset P dec₁ = @M.cutFinset P dec₂ := by
  ext e; rw [@mem_cutFinset_iff M P dec₁ e, @mem_cutFinset_iff M P dec₂ e]

private theorem edgeIndicator_cutFinset_ker_eq_coboundary (f : M.Vertex → Fin 2)
    [DecidableRel (Setoid.ker f).r] :
    M.edgeIndicator (M.cutFinset (Setoid.ker f)) =
      M.coboundary (fun v ↦ if f v = 0 then (0 : ZMod 2) else 1) := by
  ext e; obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
  have hmem : M.edgeOf d ∈ M.cutFinset (Setoid.ker f) ↔
      f (M.vertexOf d) ≠ f (M.vertexOf (M.edgeRev d)) := by
    rw [mem_cutFinset_iff]
    constructor
    · rintro ⟨d', hed, hne⟩; rcases M.edgeOf_eq_edgeOf_iff.mp hed with rfl | rfl
      · exact hne
      · change f (M.vertexOf (M.edgeRev d)) ≠ f (M.vertexOf (M.edgeRev (M.edgeRev d))) at hne
        rw [M.edgeRev_apply_apply] at hne; exact hne.symm
    · exact fun hne ↦ ⟨d, rfl, hne⟩
  simp only [edgeIndicator_apply, hmem, coboundary_edgeOf]
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  by_cases hne : f (M.vertexOf d) = f (M.vertexOf (M.edgeRev d))
  · rw [ite_eq_right_iff.mpr fun h ↦ (h hne).elim]
    rcases h01 (f (M.vertexOf d)) with ha | ha <;>
      rcases h01 (f (M.vertexOf (M.edgeRev d))) with hb | hb <;> rw [ha, hb]
    · decide
    · exact absurd (ha.symm.trans (hne.trans hb)) (by decide)
    · exact absurd (ha.symm.trans (hne.trans hb)) (by decide)
    · decide
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hne).elim]
    rcases h01 (f (M.vertexOf d)) with ha | ha <;>
      rcases h01 (f (M.vertexOf (M.edgeRev d))) with hb | hb <;> rw [ha, hb]
    · exact absurd (ha.trans hb.symm) hne
    · decide
    · decide
    · exact absurd (ha.trans hb.symm) hne

/-- For any two-part vertex partition `P = Setoid.ker f`, the indicator of `M.cutFinset P` belongs
to `M.cutSpace`. -/
theorem edgeIndicator_cutFinset_mem_cutSpace (P : Setoid M.Vertex) [DecidableRel P.r]
    (hP : ∃ f : M.Vertex → Fin 2, P = Setoid.ker f) :
    M.edgeIndicator (M.cutFinset P) ∈ M.cutSpace := by
  obtain ⟨f, rfl⟩ := hP; rw [M.edgeIndicator_cutFinset_ker_eq_coboundary f]; exact ⟨_, rfl⟩

/-- For every vertex partition `P : Setoid M.Vertex`, its cutset `M.cutFinset P` is bridge-free
in `M.dual`. -/
theorem isBridgeFree_dual_cutFinset (P : Setoid M.Vertex) [DecidableRel P.r] :
    M.dual.IsBridgeFree (M.cutFinset P) := by
  let f : M.Vertex → M.Vertex → Fin 2 := fun v w ↦ if P v w then 0 else 1
  have hunion : M.cutFinset P = Finset.univ.biUnion fun v : M.Vertex ↦
      M.edgeSupport (M.coboundary (fun w ↦ if f v w = 0 then (0 : ZMod 2) else 1)) := by
    ext e; obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    rw [mem_cutFinset_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨d', hed, hne⟩; refine ⟨M.vertexOf d', Finset.mem_univ _, ?_⟩
      rw [mem_edgeSupport, ← hed, coboundary_edgeOf]; simp [f, hne]
    · rintro ⟨v, _, hv⟩; rw [mem_edgeSupport, coboundary_edgeOf] at hv
      refine ⟨d, rfl, fun heqv ↦ ?_⟩
      have hiff : P v (M.vertexOf d) ↔ P v (M.vertexOf (M.edgeRev d)) :=
        ⟨fun h ↦ P.trans h heqv, fun h ↦ P.trans h (P.symm heqv)⟩
      by_cases hvd : P v (M.vertexOf d)
      · have hvd' : P v (M.vertexOf (M.edgeRev d)) := hiff.mp hvd; simp [f, hvd, hvd'] at hv
      · have hvd' : ¬ P v (M.vertexOf (M.edgeRev d)) := fun h ↦ hvd (hiff.mpr h)
        simp [f, hvd, hvd', CharTwo.add_self_eq_zero] at hv
  rw [hunion]
  refine Finset.induction_on (Finset.univ : Finset M.Vertex) ?_ fun v s _ ih ↦ ?_
  · rw [Finset.biUnion_empty]; exact M.dual.isBridgeFree_empty
  · rw [Finset.biUnion_insert]
    exact IsBridgeFree.union
      (isBridgeFree_edgeSupport_of_mem_cycleSpace (M.cutSpace_le_dual_cycleSpace ⟨_, rfl⟩)) ih

/-- A vertex partition `P : Setoid M.Vertex` is **connected** when every two equivalent vertices are
joined by a walk whose edges all stay inside their common `P`-equivalence class. -/
def IsConnectedPartition (P : Setoid M.Vertex) : Prop :=
  ∀ u v : M.Vertex, P u v →
    Relation.ReflTransGen
      (fun x y ↦ P x y ∧ ∃ d : M.D, M.vertexOf d = x ∧ M.vertexOf (M.edgeRev d) = y) u v

/-- Definitional equation for `RibbonGraph.IsConnectedPartition`. -/
theorem isConnectedPartition_def (P : Setoid M.Vertex) :
    M.IsConnectedPartition P =
      (∀ u v : M.Vertex, P u v →
        Relation.ReflTransGen
          (fun x y ↦ P x y ∧ ∃ d : M.D, M.vertexOf d = x ∧ M.vertexOf (M.edgeRev d) = y) u v) :=
  (rfl)

/-- Characterization of `RibbonGraph.IsConnectedPartition`. -/
@[simp, grind =] theorem isConnectedPartition_iff (P : Setoid M.Vertex) :
    M.IsConnectedPartition P ↔
      ∀ u v : M.Vertex, P u v →
        Relation.ReflTransGen
          (fun x y ↦ P x y ∧ ∃ d : M.D, M.vertexOf d = x ∧ M.vertexOf (M.edgeRev d) = y) u v :=
  Iff.rfl

/-- Dual vertex partition induced by an edge subset `S : Finset M.Edge`: two vertices are equivalent
iff they are reachable from one another using edges in `Finset.univ \ S`. -/
def dualPartition (S : Finset M.Edge) : Setoid M.Vertex where
  r := M.EdgeSubgraphReachable (Finset.univ \ S)
  iseqv := by
    exact ⟨fun _ ↦ Relation.ReflTransGen.refl,
      fun h ↦ M.edgeSubgraphReachable_symm h,
      fun h₁ h₂ ↦ Relation.ReflTransGen.trans h₁ h₂⟩

/-- Definitional equation for `RibbonGraph.dualPartition`. -/
theorem dualPartition_def (S : Finset M.Edge) :
    (M.dualPartition S).r = M.EdgeSubgraphReachable (Finset.univ \ S) := (rfl)

/-- Characterization of equivalence in `M.dualPartition S`. -/
@[simp] theorem dualPartition_apply (S : Finset M.Edge) (u v : M.Vertex) :
    (M.dualPartition S) u v ↔ M.EdgeSubgraphReachable (Finset.univ \ S) u v := Iff.rfl

/-- Every `M.dualPartition S` is a connected vertex partition. -/
theorem isConnectedPartition_dualPartition (S : Finset M.Edge) :
    M.IsConnectedPartition (M.dualPartition S) := by
  intro u v huv
  change Relation.ReflTransGen (M.EdgeSubgraphAdj (Finset.univ \ S)) u v at huv
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih =>
    obtain ⟨d, hd, hx, hy⟩ := hxy
    exact ih.tail ⟨Relation.ReflTransGen.single ⟨d, hd, hx, hy⟩, d, hx, hy⟩

/-- For any connected vertex partition `P`, `M.dualPartition (M.cutFinset P) = P`. -/
theorem dualPartition_cutFinset_of_isConnectedPartition {P : Setoid M.Vertex}
    [DecidableRel P.r] (hP : M.IsConnectedPartition P) :
    M.dualPartition (M.cutFinset P) = P := by
  ext u v; rw [dualPartition_apply, edgeSubgraphReachable_iff]
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact P.refl v
    | @head a b hadj _ ih =>
      obtain ⟨d, hd, rfl, rfl⟩ := hadj
      rw [Finset.mem_sdiff, mem_cutFinset_iff] at hd
      have hab : P (M.vertexOf d) (M.vertexOf (M.edgeRev d)) := by
        by_contra hnot; exact hd.2 ⟨d, rfl, hnot⟩
      exact P.trans hab ih
  · intro huv; have hwalk := hP u v huv; clear huv
    induction hwalk with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      obtain ⟨hxy, d, hx, hy⟩ := hstep
      refine ih.tail ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hx, hy⟩
      rw [mem_cutFinset_iff]; rintro ⟨d', hed, hne⟩
      rcases M.edgeOf_eq_edgeOf_iff.mp hed with rfl | rfl
      · exact hne (hx ▸ hy ▸ hxy)
      · rw [M.edgeRev_apply_apply] at hne; exact hne (hy ▸ hx ▸ P.symm hxy)

/-- For a planar ribbon graph `M` and a dual bridge-free edge set `S`,
`M.cutFinset (M.dualPartition S) = S`. -/
theorem cutFinset_dualPartition_of_isPlanar_of_isBridgeFree (hP : M.IsPlanar)
    {S : Finset M.Edge} (hS : M.dual.IsBridgeFree S)
    [DecidableRel (M.dualPartition S).r] :
    M.cutFinset (M.dualPartition S) = S := by
  ext e; rw [mem_cutFinset_iff]
  constructor
  · rintro ⟨d, rfl, hnreach⟩; by_contra heS
    exact hnreach (Relation.ReflTransGen.single
      ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heS⟩, rfl, rfl⟩)
  · intro heS; obtain ⟨d₀, rfl⟩ := M.edgeOf_surjective e
    refine ⟨d₀, rfl, fun hreach ↦ ?_⟩
    obtain ⟨y, hyS, hyb⟩ := M.exists_chain_of_edgeSubgraphReachable hreach
    have hy_cyc : M.edgeIndicator {M.edgeOf d₀} + y ∈ M.cycleSpace := by
      rw [mem_cycleSpace_iff, map_add, M.boundary_edgeIndicator_singleton d₀, hyb]
      ext v; simp [CharTwo.add_self_eq_zero]
    have hy_dual : M.edgeIndicator {M.edgeOf d₀} + y ∈ M.dual.cutSpace := by
      rw [← M.cycleSpace_eq_dual_cutSpace hP]; exact hy_cyc
    obtain ⟨f, hf⟩ := (M.dual.mem_cutSpace_iff _).mp hy_dual
    obtain ⟨x, hx_cyc, hex, hxS⟩ :=
      (M.dual.isBridgeFree_iff_forall_exists_mem_cycleSpace S).mp hS (M.edgeOf d₀) heS
    let x' : M.Edge → ZMod 2 := x
    have hadj : ∑ e' : M.Edge, (M.edgeIndicator {M.edgeOf d₀} e' + y e') * x' e' = 0 := by
      have hsum : ∑ e' : M.dual.Edge, M.dual.coboundary f e' * x e' = 0 := by
        rw [M.dual.sum_coboundary_mul]
        have hx0 : M.dual.boundary x = 0 := (M.dual.mem_cycleSpace_iff x).mp hx_cyc
        rw [hx0]; simp
      have hcongr : ∑ e' : M.Edge, (M.edgeIndicator {M.edgeOf d₀} e' + y e') * x' e' =
          ∑ e' : M.dual.Edge, M.dual.coboundary f e' * x e' :=
        Finset.sum_congr rfl fun e' _ ↦ congrArg (· * x e') (congrFun hf e').symm
      exact hcongr.trans hsum
    have hprod : ∑ e' : M.Edge, (M.edgeIndicator {M.edgeOf d₀} e' + y e') * x' e' = 1 := by
      rw [Finset.sum_eq_single (M.edgeOf d₀)]
      · have hye : y (M.edgeOf d₀) = 0 := by
          rcases zmodTwo_eq_zero_or_one (y (M.edgeOf d₀)) with h0 | h1
          · exact h0
          · exact ((Finset.mem_sdiff.mp (hyS ((M.mem_edgeSupport y _).mpr h1))).2 heS).elim
        have hxe : x' (M.edgeOf d₀) = 1 := (M.dual.mem_edgeSupport x _).mp hex
        simp [hye, hxe]
      · intro e' _ hne
        rcases zmodTwo_eq_zero_or_one (x' e') with hx0 | hx1
        · simp [hx0]
        · have he'S : e' ∈ S := hxS ((M.dual.mem_edgeSupport x e').mpr hx1)
          have hye' : y e' = 0 := by
            rcases zmodTwo_eq_zero_or_one (y e') with hy0 | hy1
            · exact hy0
            · exact ((Finset.mem_sdiff.mp
                (hyS ((M.mem_edgeSupport y e').mpr hy1))).2 he'S).elim
          simp [hne, hye']
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hadj] at hprod; exact zero_ne_one hprod

/-- **Planar connected-partition / dual bridge-free subgraph bijection**: for any planar ribbon
graph `M`, connected vertex partitions of `M` are in canonical bijection with bridge-free edge
subsets of `M.dual`. -/
noncomputable def planarConnectedPartitionEquivDualBridgeFree (hP : M.IsPlanar) :
    {P : Setoid M.Vertex // M.IsConnectedPartition P} ≃
      {S : Finset M.Edge // M.dual.IsBridgeFree S} where
  toFun P := by classical exact ⟨M.cutFinset P.1, M.isBridgeFree_dual_cutFinset P.1⟩
  invFun S := ⟨M.dualPartition S.1, M.isConnectedPartition_dualPartition S.1⟩
  left_inv P := by
    classical exact Subtype.ext (M.dualPartition_cutFinset_of_isConnectedPartition P.2)
  right_inv S := by
    classical exact Subtype.ext (M.cutFinset_dualPartition_of_isPlanar_of_isBridgeFree hP S.2)

/-- Evaluation of `planarConnectedPartitionEquivDualBridgeFree` for any `DecidableRel` instance. -/
@[simp]
theorem planarConnectedPartitionEquivDualBridgeFree_apply (hP : M.IsPlanar)
    (P : {P : Setoid M.Vertex // M.IsConnectedPartition P}) [inst : DecidableRel P.1.r] :
    (M.planarConnectedPartitionEquivDualBridgeFree hP P : Finset M.Edge) = M.cutFinset P.1 := by
  change @M.cutFinset P.1 (Classical.decRel P.1.r) = @M.cutFinset P.1 inst
  exact M.cutFinset_congr_decidable P.1 (Classical.decRel P.1.r) inst

/-- Inverse evaluation of `planarConnectedPartitionEquivDualBridgeFree`. -/
@[simp]
theorem planarConnectedPartitionEquivDualBridgeFree_symm_apply (hP : M.IsPlanar)
    (S : {S : Finset M.Edge // M.dual.IsBridgeFree S}) :
    ((M.planarConnectedPartitionEquivDualBridgeFree hP).symm S : Setoid M.Vertex) =
      M.dualPartition S.1 := (rfl)

/-- **Two-part partition / cutspace bijection**: for any connected ribbon graph `M`, vertex
partitions into at most two parts (`∃ f : M.Vertex → Fin 2, P = Setoid.ker f`) are in canonical
bijection with `M.cutSpace`. -/
noncomputable def twoPartPartitionEquivCutSpace (hM : M.IsConnected) :
    {P : Setoid M.Vertex // ∃ f : M.Vertex → Fin 2, P = Setoid.ker f} ≃ M.cutSpace where
  toFun P :=
    ⟨M.edgeIndicator (@M.cutFinset P.1 (Classical.decRel P.1.r)),
      @M.edgeIndicator_cutFinset_mem_cutSpace P.1 (Classical.decRel P.1.r) P.2⟩
  invFun x :=
    let g := Classical.choose ((M.mem_cutSpace_iff x.1).mp x.2)
    let f : M.Vertex → Fin 2 := fun v ↦ if g v = 0 then 0 else 1
    ⟨Setoid.ker f, ⟨f, rfl⟩⟩
  left_inv P := by
    rcases P with ⟨P, f₀, rfl⟩; apply Subtype.ext; dsimp only
    let pf : ∃ f : M.Vertex → ZMod 2,
        M.coboundary f = M.edgeIndicator (@M.cutFinset (Setoid.ker f₀) (Classical.decRel _)) :=
      (M.mem_cutSpace_iff _).mp
        (@M.edgeIndicator_cutFinset_mem_cutSpace (Setoid.ker f₀) (Classical.decRel _) ⟨f₀, rfl⟩)
    let g := Classical.choose pf
    have hg : M.coboundary g =
        M.edgeIndicator (@M.cutFinset (Setoid.ker f₀) (Classical.decRel _)) :=
      Classical.choose_spec pf
    let g₀ : M.Vertex → ZMod 2 := fun v ↦ if f₀ v = 0 then (0 : ZMod 2) else 1
    have hker : g - g₀ ∈ LinearMap.ker M.coboundary := by
      rw [LinearMap.mem_ker, map_sub, hg,
        (@M.edgeIndicator_cutFinset_ker_eq_coboundary f₀ (Classical.decRel _)).symm, sub_self]
    rw [M.ker_coboundary_eq_range_const hM] at hker; obtain ⟨c, hc⟩ := hker; ext u v
    change (if g u = 0 then (0 : Fin 2) else 1) = (if g v = 0 then 0 else 1) ↔ f₀ u = f₀ v
    have hgu : g u = g₀ u + c := eq_add_of_sub_eq' (congrFun hc u).symm
    have hgv : g v = g₀ v + c := eq_add_of_sub_eq' (congrFun hc v).symm
    have hinj_z : Function.Injective (fun z : ZMod 2 ↦ if z = 0 then (0 : Fin 2) else 1) := by
      intro a b h
      rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;>
        rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;> simp_all
    have hinj_f : Function.Injective (fun a : Fin 2 ↦ if a = 0 then (0 : ZMod 2) else 1) := by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all
    rw [hinj_z.eq_iff, hgu, hgv, add_left_inj]; exact hinj_f.eq_iff
  right_inv x := by
    apply Subtype.ext; dsimp only
    let pf : ∃ f : M.Vertex → ZMod 2, M.coboundary f = x.1 := (M.mem_cutSpace_iff x.1).mp x.2
    let g := Classical.choose pf; have hg : M.coboundary g = x.1 := Classical.choose_spec pf
    let f : M.Vertex → Fin 2 := fun v ↦ if g v = 0 then 0 else 1
    change M.edgeIndicator (@M.cutFinset (Setoid.ker f) (Classical.decRel _)) = x.1
    rw [@M.edgeIndicator_cutFinset_ker_eq_coboundary f (Classical.decRel _), ← hg]
    congr 1; ext v; rcases zmodTwo_eq_zero_or_one (g v) with h | h <;> simp [f, h]

/-- Evaluation of `twoPartPartitionEquivCutSpace` for any `DecidableRel` instance. -/
@[simp]
theorem twoPartPartitionEquivCutSpace_apply (hM : M.IsConnected)
    (P : {P : Setoid M.Vertex // ∃ f : M.Vertex → Fin 2, P = Setoid.ker f})
    [inst : DecidableRel P.1.r] :
    (M.twoPartPartitionEquivCutSpace hM P : M.Edge → ZMod 2) =
      M.edgeIndicator (M.cutFinset P.1) := by
  change M.edgeIndicator (@M.cutFinset P.1 (Classical.decRel P.1.r)) =
    M.edgeIndicator (@M.cutFinset P.1 inst)
  rw [M.cutFinset_congr_decidable P.1 (Classical.decRel P.1.r) inst]

/-- **Planar two-part partition / dual cycle-space bijection**: for any planar ribbon graph `M`,
vertex partitions into at most two parts are in canonical bijection with `M.dual.cycleSpace`. -/
noncomputable def planarTwoPartPartitionEquivDualCycleSpace (hP : M.IsPlanar) :
    {P : Setoid M.Vertex // ∃ f : M.Vertex → Fin 2, P = Setoid.ker f} ≃ M.dual.cycleSpace :=
  (M.twoPartPartitionEquivCutSpace (M.isPlanar_iff.mp hP).1).trans
    (M.cutSpaceEquivDualCycleSpace hP).toEquiv

/-- Evaluation of `planarTwoPartPartitionEquivDualCycleSpace` for any `DecidableRel` instance. -/
@[simp]
theorem planarTwoPartPartitionEquivDualCycleSpace_apply (hP : M.IsPlanar)
    (P : {P : Setoid M.Vertex // ∃ f : M.Vertex → Fin 2, P = Setoid.ker f})
    [DecidableRel P.1.r] :
    (M.planarTwoPartPartitionEquivDualCycleSpace hP P).1 = M.edgeIndicator (M.cutFinset P.1) := by
  change ((M.cutSpaceEquivDualCycleSpace hP)
    (M.twoPartPartitionEquivCutSpace (M.isPlanar_iff.mp hP).1 P)).1 =
    M.edgeIndicator (M.cutFinset P.1)
  rw [cutSpaceEquivDualCycleSpace_apply, twoPartPartitionEquivCutSpace_apply]

end BridgeFreeAndPartitions

/-! ### Part 5: Concrete Planar and Toroidal Witnesses -/

section ConcreteWitnesses

private theorem vertexCount_eq_of_reps (M : RibbonGraph.{0}) {k : ℕ} (reps : Fin k → M.D)
    (hcover : ∀ x : M.D, ∃ i : Fin k, M.vertexOf (reps i) = M.vertexOf x)
    (hdisj : ∀ i j : Fin k, M.vertexOf (reps i) = M.vertexOf (reps j) → i = j) :
    M.vertexCount = k := by
  have hbij : Function.Bijective (fun i : Fin k ↦ M.vertexOf (reps i)) :=
    ⟨hdisj, fun v ↦ let ⟨x, hx⟩ := M.vertexOf_surjective v; hx ▸ hcover x⟩
  simpa [M.vertexCount_def] using (Fintype.card_of_bijective hbij).symm

private theorem faceCount_eq_of_reps (M : RibbonGraph.{0}) {k : ℕ} (reps : Fin k → M.D)
    (hcover : ∀ x : M.D, ∃ i : Fin k, M.faceOf (reps i) = M.faceOf x)
    (hdisj : ∀ i j : Fin k, M.faceOf (reps i) = M.faceOf (reps j) → i = j) :
    M.faceCount = k := by
  have hbij : Function.Bijective (fun i : Fin k ↦ M.faceOf (reps i)) :=
    ⟨hdisj, fun f ↦ let ⟨x, hx⟩ := M.faceOf_surjective f; hx ▸ hcover x⟩
  simpa [M.faceCount_def] using (Fintype.card_of_bijective hbij).symm

/-- `planarSquareCycle` has `4` vertices. -/
@[simp] theorem vertexCount_planarSquareCycle : planarSquareCycle.vertexCount = 4 :=
  vertexCount_eq_of_reps planarSquareCycle (![0, 2, 4, 6] : Fin 4 → Fin 8) (by decide) (by decide)

/-- `planarSquareCycle` has `4` edges. -/
@[simp] theorem edgeCount_planarSquareCycle : planarSquareCycle.edgeCount = 4 := by
  have h := planarSquareCycle.two_mul_edgeCount
  rw [show Fintype.card planarSquareCycle.D = 8 from Fintype.card_fin 8] at h; omega

/-- `planarSquareCycle` has `2` faces. -/
@[simp] theorem faceCount_planarSquareCycle : planarSquareCycle.faceCount = 2 :=
  faceCount_eq_of_reps planarSquareCycle (![0, 1] : Fin 2 → Fin 8) (by decide) (by decide)

/-- `planarSquareCycle` has Euler characteristic `2`. -/
@[simp] theorem eulerChar_planarSquareCycle : planarSquareCycle.eulerChar = 2 := by
  rw [planarSquareCycle.eulerChar_def, vertexCount_planarSquareCycle,
    edgeCount_planarSquareCycle, faceCount_planarSquareCycle]; rfl

/-- `planarSquareCycle` is connected. -/
@[simp] theorem isConnected_planarSquareCycle : planarSquareCycle.IsConnected := by
  have hfold : ∀ (l : List Bool) (d₀ : planarSquareCycle.D), ∃ g : planarSquareCycle.monodromyGroup,
      (g : Equiv.Perm planarSquareCycle.D) d₀ = l.foldl
        (fun d b ↦ if b then planarSquareCycle.rot d else planarSquareCycle.edgeRev d) d₀ := by
    intro l; induction l with
    | nil => intro d₀; exact ⟨1, rfl⟩
    | cons b bs ih =>
      intro d₀
      obtain ⟨g, hg⟩ := ih (if b then planarSquareCycle.rot d₀ else planarSquareCycle.edgeRev d₀)
      let s : planarSquareCycle.monodromyGroup :=
        if b then ⟨planarSquareCycle.rot, planarSquareCycle.rot_mem_monodromyGroup⟩
        else ⟨planarSquareCycle.edgeRev, planarSquareCycle.edgeRev_mem_monodromyGroup⟩
      refine ⟨g * s, ?_⟩
      change (g : Equiv.Perm planarSquareCycle.D) ((s : Equiv.Perm planarSquareCycle.D) d₀) = _
      have hs : (s : Equiv.Perm planarSquareCycle.D) d₀ =
          if b then planarSquareCycle.rot d₀ else planarSquareCycle.edgeRev d₀ := by cases b <;> rfl
      rw [hs, hg]; rfl
  let steps : Fin 8 → List Bool :=
    ![[], [true], [true, false, true, false, true, false],
      [true, false, true, false, true, false, true], [true, false, true, false],
      [true, false, true, false, true], [true, false], [true, false, true]]
  have hsteps : ∀ x : Fin 8, (steps x).foldl (fun d b ↦ if b then planarSquareCycle.rot d
      else planarSquareCycle.edgeRev d) (0 : Fin 8) = x := by decide
  refine planarSquareCycle.isConnected_iff.mpr ⟨⟨(0 : Fin 8)⟩, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨gx, hgx⟩ := hfold (steps x) (0 : Fin 8); obtain ⟨gy, hgy⟩ := hfold (steps y) (0 : Fin 8)
  refine ⟨gy * gx⁻¹, ?_⟩
  let gx1 : Equiv.Perm (Fin 8) := gx.1; let gy1 : Equiv.Perm (Fin 8) := gy.1
  change gy1 (gx1⁻¹ x) = y
  have hinv : gx1⁻¹ x = (0 : Fin 8) := by
    have hgx' : gx1 0 = x := hgx.trans (hsteps x)
    rw [Equiv.Perm.inv_def, ← hgx', Equiv.symm_apply_apply]
  exact (congrArg gy1 hinv).trans (hgy.trans (hsteps y))

/-- `planarSquareCycle` is planar. -/
@[simp] theorem isPlanar_planarSquareCycle : planarSquareCycle.IsPlanar :=
  planarSquareCycle.isPlanar_iff_eulerChar_eq_two.mpr
    ⟨isConnected_planarSquareCycle, eulerChar_planarSquareCycle⟩

/-- Cut–cycle duality equality on the planar `4`-cycle `planarSquareCycle`. -/
theorem cutSpace_planarSquareCycle :
    planarSquareCycle.cutSpace = planarSquareCycle.dual.cycleSpace :=
  planarSquareCycle.cutSpace_eq_dual_cycleSpace isPlanar_planarSquareCycle

/-- Cycle–cut duality equality on the planar `4`-cycle `planarSquareCycle`. -/
theorem cycleSpace_planarSquareCycle :
    planarSquareCycle.cycleSpace = planarSquareCycle.dual.cutSpace :=
  planarSquareCycle.cycleSpace_eq_dual_cutSpace isPlanar_planarSquareCycle

/-- Cut–cycle duality equality on `planarBouquet`. -/
theorem cutSpace_planarBouquet : planarBouquet.cutSpace = planarBouquet.dual.cycleSpace :=
  planarBouquet.cutSpace_eq_dual_cycleSpace isPlanar_planarBouquet

/-- Cycle–cut duality equality on `planarBouquet`. -/
theorem cycleSpace_planarBouquet : planarBouquet.cycleSpace = planarBouquet.dual.cutSpace :=
  planarBouquet.cycleSpace_eq_dual_cutSpace isPlanar_planarBouquet

private theorem finrank_submodule_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {A B : Submodule (ZMod 2) V} (h : A = B) :
    Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) B := by subst h; rfl

/-- The cut space of `torusBouquet` has $\mathbb{F}_2$-dimension `0`. -/
@[simp] theorem finrank_cutSpace_torusBouquet :
    Module.finrank (ZMod 2) torusBouquet.cutSpace = 0 := by
  have h := torusBouquet.finrank_cutSpace isConnected_torusBouquet
  rw [vertexCount_torusBouquet] at h; omega

/-- The dual cycle space of `torusBouquet` has $\mathbb{F}_2$-dimension `2`. -/
@[simp] theorem finrank_dual_cycleSpace_torusBouquet :
    Module.finrank (ZMod 2) torusBouquet.dual.cycleSpace = 2 := by
  have h := torusBouquet.dual.finrank_cycleSpace
    (torusBouquet.isConnected_dual_iff.mpr isConnected_torusBouquet)
  rw [torusBouquet.vertexCount_dual, torusBouquet.edgeCount_dual,
    faceCount_torusBouquet, edgeCount_torusBouquet] at h; omega

/-- On the genus-one `torusBouquet`, `cutSpace` is strictly smaller than `dual.cycleSpace`. -/
theorem cutSpace_lt_dual_cycleSpace_torusBouquet :
    torusBouquet.cutSpace < torusBouquet.dual.cycleSpace := by
  refine lt_of_le_of_ne torusBouquet.cutSpace_le_dual_cycleSpace fun heq ↦ ?_
  have hfin : Module.finrank (ZMod 2) torusBouquet.cutSpace =
      Module.finrank (ZMod 2) torusBouquet.dual.cycleSpace := finrank_submodule_eq heq
  rw [finrank_cutSpace_torusBouquet, finrank_dual_cycleSpace_torusBouquet] at hfin; omega

/-- On the genus-one `torusBouquet`, `dual.cutSpace` is strictly smaller than `cycleSpace`. -/
theorem dual_cutSpace_lt_cycleSpace_torusBouquet :
    torusBouquet.dual.cutSpace < torusBouquet.cycleSpace := by
  refine lt_of_le_of_ne
    (torusBouquet.dual.cutSpace_le_dual_cycleSpace.trans_eq torusBouquet.dual_dual_cycleSpace)
    fun heq ↦ ?_
  have hcut : Module.finrank (ZMod 2) torusBouquet.dual.cutSpace = 0 := by
    have h := torusBouquet.dual.finrank_cutSpace
      (torusBouquet.isConnected_dual_iff.mpr isConnected_torusBouquet)
    rw [torusBouquet.vertexCount_dual, faceCount_torusBouquet] at h; omega
  have hcyc : Module.finrank (ZMod 2) torusBouquet.cycleSpace = 2 := by
    have h := torusBouquet.finrank_cycleSpace isConnected_torusBouquet
    rw [vertexCount_torusBouquet, edgeCount_torusBouquet] at h; omega
  have hfin : Module.finrank (ZMod 2) torusBouquet.dual.cutSpace =
      Module.finrank (ZMod 2) torusBouquet.cycleSpace := finrank_submodule_eq heq
  omega

/-- Separation witness on `[Nontrivial M.D]`: `planarSquareCycle` achieves `cutSpace =
dual.cycleSpace` whereas `torusBouquet` satisfies `cutSpace < dual.cycleSpace`. -/
theorem exists_nontrivial_cutSpace_eq_and_lt_dual_cycleSpace :
    (∃ M : RibbonGraph.{0}, Nontrivial M.D ∧ M.cutSpace = M.dual.cycleSpace) ∧
      (∃ M : RibbonGraph.{0}, Nontrivial M.D ∧ M.cutSpace < M.dual.cycleSpace) :=
  ⟨⟨planarSquareCycle, Fintype.one_lt_card_iff_nontrivial.mp (by decide : 1 < Fintype.card (Fin 8)),
      cutSpace_planarSquareCycle⟩,
    ⟨torusBouquet, Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_D_torusBouquet]; decide),
      cutSpace_lt_dual_cycleSpace_torusBouquet⟩⟩

end ConcreteWitnesses
end PaperLib.RibbonGraph
end
