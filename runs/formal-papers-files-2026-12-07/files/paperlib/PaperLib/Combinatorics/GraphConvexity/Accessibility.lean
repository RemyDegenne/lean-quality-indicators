module

public import PaperLib.Combinatorics.GraphConvexity.Basic

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Accessible Convex Geometries, Hull Extreme Points, and Anti-Exchange Without Empty-Set Closure

This module extends the abstract convexity framework of
`PaperLib.Combinatorics.GraphConvexity.Basic` to *accessible convex geometries*
(`Set.IsAccessibleConvexGeometry`) without assuming `∅ ∈ C`, following Edelman–Jamison (1985) and
Ahrens–Gordon–McMahon (1999).

In an accessible convex geometry `C : Set (Set α)`, `Set.univ ∈ C`, `C` is closed under nonempty
intersections `⋂₀ D`, and every proper closed set `K ∈ C` (`K ≠ Set.univ`) admits an exterior
point `a ∉ K` with `insert a K ∈ C`. Removing the empty-set axiom `∅ ∈ C` leaves the intersection
`⋂₀ C` possibly nonempty while preserving the full finite Minkowski–Krein–Milman and anti-exchange
theory once extreme points are formulated via the hull extreme-point operator
`Set.hullExt C A := {a ∈ A | a ∉ convexityHull C (A \ {a})}`:

1. **Accessible convex geometries (`def:gc_accessible_convex_geometry`)**:
   - `Set.IsAccessibleConvexGeometry`, `_def`, `@[grind =] _iff`, `.univ_mem`,
     `.sInter_nonempty_mem`, `.sInter_mem`, `.inter_mem`, `.iInter_mem`, `.accessible`,
     `.convexityHull_mem`, `.convexityHull_idem`, `.convexityHull_eq_self_iff`, and the finite
     binary-intersection criterion `Set.isAccessibleConvexGeometry_of_finite`.
2. **Hull extreme points (`def:gc_hull_ext`, `prop:gc_hull_ext_basic`)**:
   - `Set.hullExt`, `Set.hullExt_def`, `@[simp, grind =] Set.mem_hullExt_iff`,
     `Set.hullExt_subset`, `@[simp] Set.hullExt_empty`, and the unconditional inclusion
     `Set.hullExt_convexityHull_subset`.
   - Equivalence with `Set.convexityExt` on closed sets `K ∈ C`:
     `Set.IsAccessibleConvexGeometry.mem_hullExt_iff_sdiff_mem` and
     `Set.IsAccessibleConvexGeometry.hullExt_eq_convexityExt`.
3. **Chain-intersection, Krein–Milman, and Edelman–Jamison without `∅ ∈ C`
   (`thm:gc_accessible_krein_milman`, `thm:gc_accessible_edelman_jamison`)**:
   - `Set.IsAccessibleConvexGeometry.exists_sdiff_singleton_mem` via maximal proper-avoiding
     closed supersets (equivalently intersecting an accessibility chain from `K` to `Set.univ`
     with `L`).
   - `Set.IsAccessibleConvexGeometry.convexityHull_hullExt` and
     `Set.IsAccessibleConvexGeometry.convexityHull_hullExt_mem` for arbitrary finite subsets and
     closed sets.
   - `Set.IsAccessibleConvexGeometry.hasAntiExchange`,
     `Set.isAccessibleConvexGeometry_iff_hasAntiExchange`,
     `Set.IsConvexGeometryFamily.isAccessibleConvexGeometry`, and
     `Set.isAccessibleConvexGeometry_and_empty_iff_isConvexGeometryFamily`.
4. **Independence witness on `Fin 4` (`prop:gc_fin4_no_empty_witness`)**:
   - `Set.fin4NoEmptyConvexGeometry := {{1, 2, 3}, Set.univ}`, proving accessibility and
     anti-exchange while `∅ ∉ C` and computing `hullExt` and `convexityHull` explicitly.

## Main declarations

- `Set.IsAccessibleConvexGeometry`, `Set.isAccessibleConvexGeometry_def`,
  `Set.isAccessibleConvexGeometry_iff`, `Set.isAccessibleConvexGeometry_of_finite`: accessible
  convex geometry predicate, closure API, and finite binary-intersection characterization.
- `Set.hullExt`, `Set.hullExt_def`, `Set.mem_hullExt_iff`, `Set.hullExt_subset`,
  `Set.hullExt_empty`, `Set.hullExt_convexityHull_subset`,
  `Set.IsAccessibleConvexGeometry.mem_hullExt_iff_sdiff_mem`,
  `Set.IsAccessibleConvexGeometry.hullExt_eq_convexityExt`: hull-based extreme points and
  coincidence with deletion extreme points on convex sets.
- `Set.IsAccessibleConvexGeometry.exists_sdiff_singleton_mem`,
  `Set.IsAccessibleConvexGeometry.convexityHull_hullExt`,
  `Set.IsAccessibleConvexGeometry.convexityHull_hullExt_mem`,
  `Set.IsAccessibleConvexGeometry.hasAntiExchange`,
  `Set.isAccessibleConvexGeometry_iff_hasAntiExchange`,
  `Set.IsConvexGeometryFamily.isAccessibleConvexGeometry`,
  `Set.isAccessibleConvexGeometry_and_empty_iff_isConvexGeometryFamily`: Krein–Milman and
  Edelman–Jamison characterizations for finite accessible convex geometries.
- `Set.fin4NoEmptyConvexGeometry`: concrete `Fin 4` witness separating
  `Set.IsAccessibleConvexGeometry` from `Set.IsConvexGeometryFamily`.
-/

public section

namespace Set

/-! ### Accessible Convex Geometries -/

section AccessibleConvexGeometry

variable {α : Type*} {C : Set (Set α)}

/-- A collection `C : Set (Set α)` is an *accessible convex geometry* (without requiring `∅ ∈ C`)
if `Set.univ ∈ C`, `C` is closed under intersections of nonempty subfamilies, and every proper
member `K ∈ C` (`K ≠ Set.univ`) admits `a ∉ K` with `insert a K ∈ C`. -/
def IsAccessibleConvexGeometry (C : Set (Set α)) : Prop :=
  Set.univ ∈ C ∧
    (∀ ⦃D : Set (Set α)⦄, D.Nonempty → D ⊆ C → ⋂₀ D ∈ C) ∧
    (∀ ⦃K : Set α⦄, K ∈ C → K ≠ Set.univ → ∃ a ∉ K, insert a K ∈ C)

/-- Definitional equality for `Set.IsAccessibleConvexGeometry`. -/
theorem isAccessibleConvexGeometry_def (C : Set (Set α)) :
    IsAccessibleConvexGeometry C =
      (Set.univ ∈ C ∧
        (∀ ⦃D : Set (Set α)⦄, D.Nonempty → D ⊆ C → ⋂₀ D ∈ C) ∧
        (∀ ⦃K : Set α⦄, K ∈ C → K ≠ Set.univ → ∃ a ∉ K, insert a K ∈ C)) := by
  rfl

/-- Logical characterization of `Set.IsAccessibleConvexGeometry`. -/
@[grind =]
theorem isAccessibleConvexGeometry_iff :
    IsAccessibleConvexGeometry C ↔
      Set.univ ∈ C ∧
        (∀ ⦃D : Set (Set α)⦄, D.Nonempty → D ⊆ C → ⋂₀ D ∈ C) ∧
        (∀ ⦃K : Set α⦄, K ∈ C → K ≠ Set.univ → ∃ a ∉ K, insert a K ∈ C) := by
  rfl

/-- The full ground set `Set.univ` belongs to every accessible convex geometry. -/
theorem IsAccessibleConvexGeometry.univ_mem (hC : IsAccessibleConvexGeometry C) :
    Set.univ ∈ C :=
  hC.1

/-- An accessible convex geometry is closed under intersections of nonempty subfamilies. -/
theorem IsAccessibleConvexGeometry.sInter_nonempty_mem (hC : IsAccessibleConvexGeometry C)
    {D : Set (Set α)} (hD : D.Nonempty) (hDC : D ⊆ C) : ⋂₀ D ∈ C :=
  hC.2.1 hD hDC

/-- An accessible convex geometry is closed under arbitrary set intersections `⋂₀ D` (including
`D = ∅`, since `⋂₀ ∅ = Set.univ ∈ C`). -/
theorem IsAccessibleConvexGeometry.sInter_mem (hC : IsAccessibleConvexGeometry C)
    ⦃D : Set (Set α)⦄ (hDC : D ⊆ C) : ⋂₀ D ∈ C := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · rw [Set.sInter_empty]
    exact hC.univ_mem
  · exact hC.sInter_nonempty_mem hD hDC

/-- An accessible convex geometry is closed under binary intersections. -/
theorem IsAccessibleConvexGeometry.inter_mem (hC : IsAccessibleConvexGeometry C) {S T : Set α}
    (hS : S ∈ C) (hT : T ∈ C) : S ∩ T ∈ C := by
  rw [← sInter_pair]
  exact hC.sInter_mem (pair_subset hS hT)

/-- An accessible convex geometry is closed under arbitrary indexed intersections `⋂ i, f i`. -/
theorem IsAccessibleConvexGeometry.iInter_mem {ι : Sort*} (hC : IsAccessibleConvexGeometry C)
    {f : ι → Set α} (hf : ∀ i, f i ∈ C) : (⋂ i, f i) ∈ C := by
  rw [← sInter_range]
  exact hC.sInter_mem (range_subset_iff.mpr hf)

/-- Every proper member `K ∈ C` (`K ≠ Set.univ`) in an accessible convex geometry admits an
exterior element `a ∉ K` with `insert a K ∈ C`. -/
theorem IsAccessibleConvexGeometry.accessible (hC : IsAccessibleConvexGeometry C) {K : Set α}
    (hK : K ∈ C) (hKne : K ≠ Set.univ) : ∃ a ∉ K, insert a K ∈ C :=
  hC.2.2 hK hKne

/-- In an accessible convex geometry, `convexityHull C S` belongs to `C` for every `S : Set α`. -/
theorem IsAccessibleConvexGeometry.convexityHull_mem (hC : IsAccessibleConvexGeometry C)
    (S : Set α) : convexityHull C S ∈ C :=
  convexityHull_mem_of_sInter hC.sInter_mem S

/-- Idempotence of `Set.convexityHull` in an accessible convex geometry. -/
theorem IsAccessibleConvexGeometry.convexityHull_idem (hC : IsAccessibleConvexGeometry C)
    (S : Set α) : convexityHull C (convexityHull C S) = convexityHull C S :=
  convexityHull_eq_self (hC.convexityHull_mem S)

/-- In an accessible convex geometry, `convexityHull C S = S` if and only if `S ∈ C`. -/
theorem IsAccessibleConvexGeometry.convexityHull_eq_self_iff (hC : IsAccessibleConvexGeometry C)
    {S : Set α} : convexityHull C S = S ↔ S ∈ C :=
  ⟨fun h ↦ h ▸ hC.convexityHull_mem S, convexityHull_eq_self⟩

/-- On a finite ground type `α`, a family `C : Set (Set α)` containing `Set.univ`, closed under
binary intersections, and satisfying single-step accessibility is an accessible convex
geometry. -/
theorem isAccessibleConvexGeometry_of_finite [Finite α] (huniv : Set.univ ∈ C)
    (hinter : ∀ ⦃S T : Set α⦄, S ∈ C → T ∈ C → S ∩ T ∈ C)
    (hacc : ∀ ⦃K : Set α⦄, K ∈ C → K ≠ Set.univ → ∃ a ∉ K, insert a K ∈ C) :
    IsAccessibleConvexGeometry C := by
  refine ⟨huniv, fun D _ hDC ↦ ?_, hacc⟩
  exact Set.Finite.induction_on_subset (motive := fun E _ ↦ ⋂₀ E ∈ C) D D.toFinite
    (by simpa using huniv) fun haD _ _ ih ↦ by
      rw [sInter_insert]
      exact hinter (hDC haD) ih

end AccessibleConvexGeometry

/-! ### Hull Extreme Points -/

section HullExt

variable {α : Type*} {C : Set (Set α)} {A : Set α}

/-- The *hull extreme-point set* `hullExt C A` of `A : Set α` with respect to `C : Set (Set α)`,
consisting of those `a ∈ A` that do not belong to `convexityHull C (A \ {a})`. -/
def hullExt (C : Set (Set α)) (A : Set α) : Set α :=
  {a ∈ A | a ∉ convexityHull C (A \ {a})}

/-- Definitional equality for `Set.hullExt`. -/
theorem hullExt_def (C : Set (Set α)) (A : Set α) :
    hullExt C A = {a ∈ A | a ∉ convexityHull C (A \ {a})} := by
  rfl

/-- Membership characterization for `Set.hullExt`. -/
@[simp, grind =]
theorem mem_hullExt_iff {a : α} :
    a ∈ hullExt C A ↔ a ∈ A ∧ a ∉ convexityHull C (A \ {a}) := by
  rfl

/-- Every hull extreme point of `A` belongs to `A`. -/
theorem hullExt_subset (C : Set (Set α)) (A : Set α) : hullExt C A ⊆ A :=
  fun _ ha ↦ ha.1

/-- The hull extreme-point set of `∅` is `∅`. -/
@[simp]
theorem hullExt_empty (C : Set (Set α)) : hullExt C ∅ = ∅ := by
  ext x
  simp

/-- **Unconditional hull–extreme inclusion** for `Set.hullExt`: for any family `C : Set (Set α)`
and any `A : Set α`, every hull extreme point of `convexityHull C A` belongs to `A`. -/
theorem hullExt_convexityHull_subset (C : Set (Set α)) (A : Set α) :
    hullExt C (convexityHull C A) ⊆ A := by
  intro a ha
  rw [mem_hullExt_iff] at ha
  by_contra haA
  have hsub : A ⊆ convexityHull C A \ {a} :=
    subset_sdiff_singleton (subset_convexityHull C A) haA
  exact ha.2 (convexityHull_mono hsub ha.1)

/-- In an accessible convex geometry, a point `a` belongs to `hullExt C K` for a convex set
`K ∈ C` if and only if `a ∈ K` and `K \ {a} ∈ C`. -/
theorem IsAccessibleConvexGeometry.mem_hullExt_iff_sdiff_mem
    (hC : IsAccessibleConvexGeometry C) {K : Set α} (hK : K ∈ C) {a : α} :
    a ∈ hullExt C K ↔ a ∈ K ∧ K \ {a} ∈ C := by
  rw [mem_hullExt_iff]
  refine ⟨fun ⟨haK, haHull⟩ ↦ ⟨haK, ?_⟩, fun ⟨haK, hKdiff⟩ ↦ ⟨haK, ?_⟩⟩
  · have hEq : convexityHull C (K \ {a}) = K \ {a} := by
      refine subset_antisymm
        (subset_sdiff_singleton (convexityHull_min sdiff_subset hK) haHull)
        (subset_convexityHull C (K \ {a}))
    exact hEq ▸ hC.convexityHull_mem (K \ {a})
  · rw [convexityHull_eq_self hKdiff]
    exact fun h ↦ h.2 rfl

/-- On any closed set `K ∈ C` of an accessible convex geometry, `hullExt C K` coincides with
`convexityExt C K`. -/
theorem IsAccessibleConvexGeometry.hullExt_eq_convexityExt
    (hC : IsAccessibleConvexGeometry C) {K : Set α} (hK : K ∈ C) :
    hullExt C K = convexityExt C K := by
  ext a
  rw [hC.mem_hullExt_iff_sdiff_mem hK, mem_convexityExt_iff]

end HullExt

/-! ### Chain-Intersection, Krein–Milman, and Edelman–Jamison Without Empty-Set Closure -/

section ChainAndAntiExchange

variable {α : Type*} {C : Set (Set α)}

/-- **Single-element deletion lemma** in a finite accessible convex geometry: whenever `K, L ∈ C`
with `K ⊂ L`, there exists `z ∈ L \ K` such that `L \ {z} ∈ C`.

Proved by taking a maximal `M ∈ C` with `K ⊆ M` and `¬ L ⊆ M` (equivalently intersecting an
accessibility chain from `K` to `Set.univ` with `L` and stopping at the first step reaching
`L`). -/
theorem IsAccessibleConvexGeometry.exists_sdiff_singleton_mem [Finite α]
    (hC : IsAccessibleConvexGeometry C) {K L : Set α} (hK : K ∈ C) (hL : L ∈ C)
    (hKL : K ⊂ L) : ∃ z ∈ L \ K, L \ {z} ∈ C := by
  let F : Set (Set α) := {M ∈ C | K ⊆ M ∧ ¬ L ⊆ M}
  have hFne : F.Nonempty := ⟨K, hK, Subset.rfl, hKL.2⟩
  obtain ⟨M, ⟨hMC, hKM, hnLM⟩, hMmax⟩ := F.toFinite.exists_maximal hFne
  have hMne : M ≠ Set.univ := fun h ↦ hnLM (h ▸ subset_univ L)
  obtain ⟨a, haM, haC⟩ := hC.accessible hMC hMne
  have hLsub : L ⊆ insert a M := by
    by_contra hnLins
    have hFins : insert a M ∈ F := ⟨haC, hKM.trans (subset_insert a M), hnLins⟩
    exact haM (hMmax hFins (subset_insert a M) (mem_insert a M))
  have haL : a ∈ L := by
    obtain ⟨x, hxL, hxM⟩ := not_subset.mp hnLM
    rcases mem_insert_iff.mp (hLsub hxL) with rfl | hxM'
    · exact hxL
    · exact absurd hxM' hxM
  have haK : a ∉ K := fun haK' ↦ haM (hKM haK')
  have hEq : L \ {a} = M ∩ L := by
    ext x
    simp only [mem_sdiff, mem_singleton_iff, mem_inter_iff]
    refine ⟨fun ⟨hxL, hxa⟩ ↦ ⟨?_, hxL⟩, fun ⟨hxM, hxL⟩ ↦ ⟨hxL, fun hxa ↦ haM (hxa ▸ hxM)⟩⟩
    rcases mem_insert_iff.mp (hLsub hxL) with rfl | hxM
    · exact absurd rfl hxa
    · exact hxM
  exact ⟨a, ⟨haL, haK⟩, hEq ▸ hC.inter_mem hMC hL⟩

/-- **Minkowski–Krein–Milman hull theorem** in a finite accessible convex geometry: for every
subset `A : Set α`, the hull of its hull extreme points `hullExt C A` recovers
`convexityHull C A`, even when `∅ ∉ C`. -/
theorem IsAccessibleConvexGeometry.convexityHull_hullExt [Finite α]
    (hC : IsAccessibleConvexGeometry C) (A : Set α) :
    convexityHull C (hullExt C A) = convexityHull C A := by
  set K := convexityHull C (hullExt C A)
  set L := convexityHull C A
  have hKC : K ∈ C := hC.convexityHull_mem (hullExt C A)
  have hLC : L ∈ C := hC.convexityHull_mem A
  have hKL : K ⊆ L := convexityHull_mono (hullExt_subset C A)
  by_contra hne
  obtain ⟨z, ⟨hzL, hzK⟩, hLdiff⟩ :=
    hC.exists_sdiff_singleton_mem hKC hLC (ssubset_of_subset_of_ne hKL hne)
  have hzExtL : z ∈ convexityExt C L := ⟨hzL, hLdiff⟩
  have hzA : z ∈ A := convexityExt_convexityHull_subset C A hzExtL
  have hAsub : A \ {z} ⊆ L \ {z} := sdiff_subset_sdiff_left (subset_convexityHull C A)
  have hnotHull : z ∉ convexityHull C (A \ {z}) :=
    fun hz ↦ (convexityHull_min hAsub hLdiff hz).2 rfl
  have hzHullExt : z ∈ hullExt C A := ⟨hzA, hnotHull⟩
  exact hzK (subset_convexityHull C (hullExt C A) hzHullExt)

/-- **Minkowski–Krein–Milman reconstruction** for closed sets in a finite accessible convex
geometry: `convexityHull C (hullExt C K) = K` for every `K ∈ C`. -/
theorem IsAccessibleConvexGeometry.convexityHull_hullExt_mem [Finite α]
    (hC : IsAccessibleConvexGeometry C) {K : Set α} (hK : K ∈ C) :
    convexityHull C (hullExt C K) = K := by
  rw [hC.convexityHull_hullExt K, convexityHull_eq_self hK]

/-- **Minkowski–Krein–Milman reconstruction via `convexityExt`** for closed sets in a finite
accessible convex geometry: `convexityHull C (convexityExt C K) = K` for every `K ∈ C`. -/
theorem IsAccessibleConvexGeometry.convexityHull_convexityExt [Finite α]
    (hC : IsAccessibleConvexGeometry C) {K : Set α} (hK : K ∈ C) :
    convexityHull C (convexityExt C K) = K := by
  rw [← hC.hullExt_eq_convexityExt hK, hC.convexityHull_hullExt_mem hK]

/-- Every finite accessible convex geometry satisfies the anti-exchange property. -/
theorem IsAccessibleConvexGeometry.hasAntiExchange [Finite α]
    (hC : IsAccessibleConvexGeometry C) : HasAntiExchange C := by
  intro S hS x y _ hyS hxy hxK hyL
  set K := convexityHull C (insert y S)
  set L := convexityHull C (insert x S)
  have hKC : K ∈ C := hC.convexityHull_mem (insert y S)
  have hLC : L ∈ C := hC.convexityHull_mem (insert x S)
  have hSK : S ⊆ K := (subset_insert y S).trans (subset_convexityHull C (insert y S))
  have hSL : S ⊆ L := (subset_insert x S).trans (subset_convexityHull C (insert x S))
  have hLK : L ⊆ K := convexityHull_min (insert_subset hxK hSK) hKC
  have hKL : K ⊆ L := convexityHull_min (insert_subset hyL hSL) hLC
  have hEq : K = L := subset_antisymm hKL hLK
  have hExtY : convexityExt C K ⊆ insert y S := convexityExt_convexityHull_subset C (insert y S)
  have hExtX : convexityExt C K ⊆ insert x S := by
    rw [hEq]
    exact convexityExt_convexityHull_subset C (insert x S)
  have hExtS : convexityExt C K ⊆ S := by
    intro u hu
    rcases hExtY hu with rfl | huS
    · rcases hExtX hu with hux | huS
      · exact absurd hux.symm hxy
      · exact huS
    · exact huS
  have hKS : K ⊆ S := by
    calc
      K = convexityHull C (convexityExt C K) := (hC.convexityHull_convexityExt hKC).symm
      _ ⊆ convexityHull C S := convexityHull_mono hExtS
      _ = S := convexityHull_eq_self hS
  exact hyS (hKS (subset_convexityHull C (insert y S) (mem_insert y S)))

/-- **Edelman–Jamison theorem without `∅ ∈ C`**: on a finite ground type `α`, a family `C`
containing `Set.univ` and closed under binary intersections is an accessible convex geometry if
and only if `C` satisfies the anti-exchange property. -/
theorem isAccessibleConvexGeometry_iff_hasAntiExchange [Finite α]
    (huniv : Set.univ ∈ C) (hinter : ∀ ⦃S T : Set α⦄, S ∈ C → T ∈ C → S ∩ T ∈ C) :
    IsAccessibleConvexGeometry C ↔ HasAntiExchange C := by
  refine ⟨IsAccessibleConvexGeometry.hasAntiExchange, fun hAE ↦ ?_⟩
  refine isAccessibleConvexGeometry_of_finite huniv hinter fun K hK hKne ↦ ?_
  have hsInter : ∀ ⦃D : Set (Set α)⦄, D.Nonempty → D ⊆ C → ⋂₀ D ∈ C := by
    intro D _ hDC
    exact Set.Finite.induction_on_subset (motive := fun E _ ↦ ⋂₀ E ∈ C) D D.toFinite
      (by simpa using huniv) fun haD _ _ ih ↦ by
        rw [sInter_insert]
        exact hinter (hDC haD) ih
  have hHullMem : ∀ S : Set α, convexityHull C S ∈ C := by
    intro S
    refine hsInter ⟨Set.univ, huniv, subset_univ S⟩ fun _ hT ↦ hT.1
  let F : Set (Set α) := {T ∈ C | K ⊂ T}
  have hFne : F.Nonempty := ⟨Set.univ, huniv, ssubset_univ_iff.mpr hKne⟩
  obtain ⟨M, ⟨hMC, hKM⟩, hMmin⟩ := F.toFinite.exists_minimal hFne
  obtain ⟨a, haM, haK⟩ := not_subset.mp hKM.2
  have hHullEq : ∀ ⦃x : α⦄, x ∈ M \ K → convexityHull C (insert x K) = M := by
    intro x hx
    have hxC : convexityHull C (insert x K) ∈ C := hHullMem (insert x K)
    have hxSub : convexityHull C (insert x K) ⊆ M :=
      convexityHull_min (insert_subset hx.1 hKM.subset) hMC
    have hKss : K ⊂ convexityHull C (insert x K) :=
      ssubset_of_subset_not_subset
        ((subset_insert x K).trans (subset_convexityHull C (insert x K)))
        fun hSub ↦ hx.2 (hSub (subset_convexityHull C (insert x K) (mem_insert x K)))
    exact subset_antisymm hxSub (hMmin ⟨hxC, hKss⟩ hxSub)
  have hMeq : M = insert a K := by
    refine subset_antisymm ?_ (insert_subset haM hKM.subset)
    intro b hbM
    by_cases hba : b = a
    · exact hba ▸ mem_insert a K
    · by_cases hbK : b ∈ K
      · exact mem_insert_of_mem a hbK
      · have haIn : a ∈ convexityHull C (insert b K) := by
          rw [hHullEq ⟨hbM, hbK⟩]
          exact haM
        have hbIn : b ∈ convexityHull C (insert a K) := by
          rw [hHullEq ⟨haM, haK⟩]
          exact hbM
        exact absurd hbIn (hAE hK haK hbK (Ne.symm hba) haIn)
  exact ⟨a, haK, hMeq ▸ hMC⟩

/-- Every finite convex geometry `Set.IsConvexGeometryFamily C` is an accessible convex
geometry. -/
theorem IsConvexGeometryFamily.isAccessibleConvexGeometry [Finite α]
    (hCG : IsConvexGeometryFamily C) : IsAccessibleConvexGeometry C :=
  (isAccessibleConvexGeometry_iff_hasAntiExchange
    hCG.isConvexityFamily.univ_mem
    (fun _ _ hS hT ↦ hCG.isConvexityFamily.inter_mem hS hT)).mpr hCG.hasAntiExchange

/-- On a finite ground type `α`, a family `C : Set (Set α)` is a convex geometry if and only if
it is an accessible convex geometry containing `∅`. -/
theorem isAccessibleConvexGeometry_and_empty_iff_isConvexGeometryFamily [Finite α] :
    (IsAccessibleConvexGeometry C ∧ ∅ ∈ C) ↔ IsConvexGeometryFamily C := by
  refine ⟨fun ⟨hC, h0⟩ ↦
      ⟨isConvexityFamily_of_finite h0 hC.univ_mem (fun _ _ hS hT ↦ hC.inter_mem hS hT),
        fun S hS ↦ ?_⟩,
    fun hCG ↦ ⟨hCG.isAccessibleConvexGeometry, hCG.isConvexityFamily.empty_mem⟩⟩
  rw [← hC.hullExt_eq_convexityExt hS, hC.convexityHull_hullExt_mem hS]

end ChainAndAntiExchange

/-! ### Independence Witness on `Fin 4` -/

section Witnesses

/-- The two-set family `{{1, 2, 3}, Set.univ}` on `Fin 4`, witnessing an accessible convex
geometry (and anti-exchange closure system) in which `∅ ∉ C` and the minimal closed set
`{1, 2, 3}` has empty `hullExt`. -/
def fin4NoEmptyConvexGeometry : Set (Set (Fin 4)) :=
  {{1, 2, 3}, Set.univ}

/-- Definitional equality for `Set.fin4NoEmptyConvexGeometry`. -/
theorem fin4NoEmptyConvexGeometry_def :
    fin4NoEmptyConvexGeometry = {{1, 2, 3}, Set.univ} := by
  rfl

/-- Membership characterization for `Set.fin4NoEmptyConvexGeometry`. -/
@[simp, grind =]
theorem mem_fin4NoEmptyConvexGeometry_iff {S : Set (Fin 4)} :
    S ∈ fin4NoEmptyConvexGeometry ↔ S = {1, 2, 3} ∨ S = Set.univ := by
  rfl

/-- The empty set does not belong to `fin4NoEmptyConvexGeometry`. -/
theorem empty_notMem_fin4NoEmptyConvexGeometry :
    (∅ : Set (Fin 4)) ∉ fin4NoEmptyConvexGeometry := by
  rw [mem_fin4NoEmptyConvexGeometry_iff]
  rintro (h | h)
  · have h1 : (1 : Fin 4) ∈ (∅ : Set (Fin 4)) := h ▸ by simp
    exact h1
  · have h0 : (0 : Fin 4) ∈ (∅ : Set (Fin 4)) := h ▸ mem_univ 0
    exact h0

/-- `fin4NoEmptyConvexGeometry` is not an abstract convexity family because `∅ ∉ C`. -/
theorem not_isConvexityFamily_fin4NoEmptyConvexGeometry :
    ¬ IsConvexityFamily fin4NoEmptyConvexGeometry :=
  fun h ↦ empty_notMem_fin4NoEmptyConvexGeometry h.empty_mem

/-- `fin4NoEmptyConvexGeometry` is not a `Set.IsConvexGeometryFamily` because `∅ ∉ C`. -/
theorem not_isConvexGeometryFamily_fin4NoEmptyConvexGeometry :
    ¬ IsConvexGeometryFamily fin4NoEmptyConvexGeometry :=
  fun h ↦ not_isConvexityFamily_fin4NoEmptyConvexGeometry h.isConvexityFamily

/-- `fin4NoEmptyConvexGeometry` is an accessible convex geometry on `Fin 4`. -/
theorem isAccessibleConvexGeometry_fin4NoEmptyConvexGeometry :
    IsAccessibleConvexGeometry fin4NoEmptyConvexGeometry := by
  refine isAccessibleConvexGeometry_of_finite (Or.inr rfl)
    (fun S T hS hT ↦ ?_) (fun K hK hKne ↦ ?_)
  · rcases hS with rfl | rfl
    · rcases hT with rfl | rfl
      · exact Or.inl (inter_self _)
      · exact Or.inl (inter_univ _)
    · rwa [univ_inter]
  · rcases hK with rfl | rfl
    · refine ⟨0, by simp, Or.inr ?_⟩
      ext x
      fin_cases x <;> simp
    · exact absurd rfl hKne

/-- `fin4NoEmptyConvexGeometry` satisfies the anti-exchange property. -/
theorem hasAntiExchange_fin4NoEmptyConvexGeometry :
    HasAntiExchange fin4NoEmptyConvexGeometry :=
  isAccessibleConvexGeometry_fin4NoEmptyConvexGeometry.hasAntiExchange

/-- The convex hull of `∅` in `fin4NoEmptyConvexGeometry` is the minimal closed set
`{1, 2, 3}`. -/
@[simp, grind =]
theorem convexityHull_fin4NoEmptyConvexGeometry_empty :
    convexityHull fin4NoEmptyConvexGeometry ∅ = {1, 2, 3} := by
  apply subset_antisymm (convexityHull_min (empty_subset _) (Or.inl rfl))
  intro x hx
  rw [mem_convexityHull_iff]
  intro T hT _
  rcases hT with rfl | rfl
  · exact hx
  · exact mem_univ x

/-- The hull extreme-point set of `{1, 2, 3}` in `fin4NoEmptyConvexGeometry` is `∅`. -/
@[simp, grind =]
theorem hullExt_fin4NoEmptyConvexGeometry_one_two_three :
    hullExt fin4NoEmptyConvexGeometry {1, 2, 3} = ∅ := by
  ext x
  simp only [mem_hullExt_iff, mem_empty_iff_false, iff_false, not_and, not_not]
  intro hx
  rw [mem_convexityHull_iff]
  intro T hT _
  rcases hT with rfl | rfl
  · exact hx
  · exact mem_univ x

/-- The hull extreme-point set of `Set.univ` in `fin4NoEmptyConvexGeometry` is `{0}`. -/
@[simp, grind =]
theorem hullExt_fin4NoEmptyConvexGeometry_univ :
    hullExt fin4NoEmptyConvexGeometry Set.univ = {0} := by
  ext x
  rw [mem_hullExt_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hx⟩ ↦ ?_, ?_⟩
  · by_contra hx0
    apply hx
    rw [mem_convexityHull_iff]
    intro T hT hsub
    have h0 : (0 : Fin 4) ∈ T := hsub ⟨mem_univ 0, fun h ↦ hx0 (Eq.symm h)⟩
    rcases hT with rfl | rfl
    · simp at h0
    · exact mem_univ x
  · rintro rfl
    refine ⟨mem_univ 0, ?_⟩
    have hdiff0 : (Set.univ : Set (Fin 4)) \ {0} = {1, 2, 3} := by
      ext y
      fin_cases y <;> simp
    rw [hdiff0, convexityHull_eq_self (Or.inl rfl)]
    simp

/-- The convex hull of `{0}` in `fin4NoEmptyConvexGeometry` is `Set.univ`. -/
@[simp, grind =]
theorem convexityHull_fin4NoEmptyConvexGeometry_zero :
    convexityHull fin4NoEmptyConvexGeometry {0} = Set.univ := by
  apply subset_antisymm (subset_univ _)
  intro x _
  rw [mem_convexityHull_iff]
  intro T hT h0T
  have h0 : (0 : Fin 4) ∈ T := h0T (mem_singleton 0)
  rcases hT with rfl | rfl
  · simp at h0
  · exact mem_univ x

end Witnesses

end Set
