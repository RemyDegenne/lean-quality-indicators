/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Luo, "Weakly convex biharmonic
   hypersurfaces in nonpositive curvature space forms are minimal", arXiv:1305.7198,
   https://arxiv.org/abs/1305.7198v1, DOI: https://doi.org/10.1007/s00025-013-0328-4. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.TensionField
public import PaperLib.Geometry.Riemannian.BiharmonicMap
public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# Core Definitions and Normal Calculus for Weakly Convex Biharmonic Hypersurfaces

Defines pointwise weak convexity (`IsWeaklyConvexAt`) and weakly convex hypersurfaces
(`IsWeaklyConvexHypersurface`) matching Yong Luo (`arXiv:1305.7198`, Abstract and Sections 1--3),
connects positive semidefiniteness of the second fundamental form to nonnegative principal
curvatures (`isWeaklyConvexAt_iff_nonneg_eigenvalues`), establishes metric compatibility of
`normalCovDeriv`, develops the unit normal / norm-gradient calculus on the non-minimal locus
`{x | meanCurvatureVector I J φ x ≠ 0}`, and records the mean-curvature-vector form of the
Euler--Lagrange biharmonic equation (equation `(1.3)` / `\label{equ3}`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set
open PaperLib.Geometry.Riemannian
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_1305_7198

/-! ### 1. Weak convexity and principal curvature characterization -/

section WeakConvexity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [T2Space M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Pointwise **weak convexity**: at `x ∈ M`, there exists a unit normal vector `ν` to
`dφ_x(T_x M)` with respect to which the second fundamental form is positive semidefinite
(equivalently, all principal curvatures are nonnegative). -/
def IsWeaklyConvexAt (φ : M → N) (x : M) : Prop :=
  ∃ ν ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ,
    ‖ν‖ = 1 ∧ ∀ u : TangentSpace I x,
      0 ≤ inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ x u u) ν

/-- A **$C^\infty$ weakly convex hypersurface** `φ : M → N` is a smooth codimension-one
isometric immersion (`dim F = dim E + 1`) that is weakly convex at every point of `M`. -/
def IsWeaklyConvexHypersurface (φ : M → N) : Prop :=
  IsIsometricImmersion I J ∞ φ ∧
    Module.finrank ℝ F = Module.finrank ℝ E + 1 ∧
    ∀ x : M, IsWeaklyConvexAt I J φ x

variable {I J}

omit [I.Boundaryless] [T2Space M] in
theorem isWeaklyConvexAt_def (φ : M → N) (x : M) :
    IsWeaklyConvexAt I J φ x ↔
      ∃ ν ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ,
        ‖ν‖ = 1 ∧ ∀ u : TangentSpace I x,
          0 ≤ inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ x u u) ν :=
  Iff.rfl

omit [I.Boundaryless] [T2Space M] in
theorem isWeaklyConvexHypersurface_def (φ : M → N) :
    IsWeaklyConvexHypersurface I J φ ↔
      IsIsometricImmersion I J ∞ φ ∧
        Module.finrank ℝ F = Module.finrank ℝ E + 1 ∧
        ∀ x : M, IsWeaklyConvexAt I J φ x :=
  Iff.rfl

omit [I.Boundaryless] [T2Space M] in
/-- Construct `IsWeaklyConvexHypersurface` from a global unit normal field `ν` having nonnegative
principal curvatures everywhere. -/
theorem isWeaklyConvexHypersurface_of_normal {φ : M → N}
    (hφ : IsIsometricImmersion I J ∞ φ) (hcodim : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    (ν : Π x : M, TangentSpace J (φ x))
    (hν_orth : ∀ x : M, ν x ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ)
    (hν_norm : ∀ x : M, ‖ν x‖ = 1)
    (hpos : ∀ (x : M) (u : TangentSpace I x),
      0 ≤ inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ x u u) (ν x)) :
    IsWeaklyConvexHypersurface I J φ :=
  ⟨hφ, hcodim, fun x ↦ ⟨ν x, hν_orth x, hν_norm x, hpos x⟩⟩

/-- **Principal curvature characterization**: for a $C^2$ map at `x` and normal vector `ν`,
positive semidefiniteness of `u ↦ ⟪II(u, u), ν⟫` holds iff the shape operator `A_ν` is positive
semidefinite, iff all eigenvalues (principal curvatures) of `A_ν` in any eigenbasis are
nonnegative. -/
theorem isWeaklyConvexAt_iff_nonneg_eigenvalues {φ : M → N} {x : M}
    (hφ : ContMDiffAt I J 2 φ x) (ν : TangentSpace J (φ x)) :
    (∀ u : TangentSpace I x,
        0 ≤ inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ x u u) ν) ↔
      let A := TauCeti.Manifold.immersionShapeOperator I J φ x ν
      have hA : A.IsSymmetric :=
        fun u w ↦ TauCeti.Manifold.inner_immersionShapeOperator_comm hφ ν u w
      ∀ k : Fin (Module.finrank ℝ E),
        0 ≤ hA.eigenvalues (TauCeti.finrank_tangentSpace (I := I) x) k := by
  let A := TauCeti.Manifold.immersionShapeOperator I J φ x ν
  have hA : A.IsSymmetric :=
    fun u w ↦ TauCeti.Manifold.inner_immersionShapeOperator_comm hφ ν u w
  dsimp only
  have hshape : ∀ u : TangentSpace I x,
      inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ x u u) ν =
        inner ℝ (A u) u :=
    fun u ↦ (TauCeti.Manifold.inner_immersionShapeOperator_apply hφ ν u u).symm
  let hn : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace (I := I) x
  let b := hA.eigenvectorBasis hn
  have hspec : ∀ k, A (b k) = (hA.eigenvalues hn k) • b k :=
    fun k ↦ hA.apply_eigenvectorBasis hn k
  constructor
  · intro hnonneg k
    have hk := hnonneg (b k)
    rw [hshape (b k), hspec k, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 k,
      one_pow, mul_one] at hk
    exact hk
  · intro heig u
    rw [hshape u]
    have hu : u = ∑ k, inner ℝ (b k) u • b k := (b.sum_repr' u).symm
    have hAu : A u = ∑ k, (hA.eigenvalues hn k * inner ℝ (b k) u) • b k := by
      conv_lhs => rw [hu, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, hspec k, smul_smul, mul_comm]
    have hinner : inner ℝ (A u) u = ∑ k, hA.eigenvalues hn k * (inner ℝ (b k) u) ^ 2 := by
      rw [hAu, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_left]
      conv_lhs => rhs; rw [hu, inner_sum]
      rw [Finset.sum_eq_single k]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow,
          mul_one]; ring
      · intro j _ hjk
        rw [real_inner_smul_right, b.orthonormal.2 hjk.symm, mul_zero]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hinner]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (heig k) (sq_nonneg _)

end WeakConvexity

/-! ### 2. Smoothness and metric compatibility of `normalCovDeriv` -/

section NormalCalculus

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [T2Space M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] in
/-- Smoothness on an open set `U` of the fiberwise inner product of two pullback bundle sections. -/
theorem contMDiffOn_inner_pullback (φ : C^∞⟮I, M; J, N⟯) {U : Set M}
    {s₁ s₂ : Π y : M, TangentSpace J (φ y)}
    (hs₁ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₁ y)) U)
    (hs₂ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₂ y)) U) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (s₁ y) (s₂ y)) U :=
  ContMDiffOn.inner_bundle (IB := J) (n := ∞) (F := F) (E := fun y : N ↦ TangentSpace J y)
    ((Bundle.Pullback.contMDiff_lift φ φ.contMDiff).comp_contMDiffOn hs₁)
    ((Bundle.Pullback.contMDiff_lift φ φ.contMDiff).comp_contMDiffOn hs₂)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] in
/-- Global smoothness of the fiberwise inner product of two smooth pullback sections. -/
theorem contMDiff_inner_pullback (φ : C^∞⟮I, M; J, N⟯)
    {s₁ s₂ : Π y : M, TangentSpace J (φ y)}
    (hs₁ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₁ y)))
    (hs₂ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₂ y))) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (s₁ y) (s₂ y)) :=
  contMDiffOn_univ.mp (contMDiffOn_inner_pullback φ hs₁.contMDiffOn hs₂.contMDiffOn)

/-- **Metric compatibility of the normal connection**: for a $C^\infty$ isometric immersion `φ` and
two sections `V, W` differentiable at `x` and normal near `x`,
`u ⟪V, W⟫ = ⟪∇^⊥_u V, W⟫ + ⟪V, ∇^⊥_u W⟫`. -/
theorem mvfderiv_inner_eq_normalCovDeriv
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) {x : M}
    {V W : Π y : M, TangentSpace J (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)) x)
    (hV_norm : ∀ᶠ y in 𝓝 x, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    (hW_norm : ∀ᶠ y in 𝓝 x, W y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ inner ℝ (V y) (W y)) x u =
      inner ℝ (TauCeti.Manifold.normalCovDeriv I J φ V x u) (W x) +
        inner ℝ (V x) (TauCeti.Manifold.normalCovDeriv I J φ W x u) := by
  have : ContMDiffVectorBundle 1 F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hmetric := (isMetricCompatible_leviCivitaConnection J).pullback φ
    (φ.contMDiff.mdifferentiable (by simp))
  have hpb := hmetric.mvfderiv_inner_eq (fun _ ↦ u) hV hW
  have hVW_eq := TauCeti.Manifold.pullback_leviCivitaConnection_normal_eq_weingarten hφ hV hV_norm u
  have hWW_eq := TauCeti.Manifold.pullback_leviCivitaConnection_normal_eq_weingarten hφ hW hW_norm u
  have htanV : inner ℝ (mfderiv I J φ x (TauCeti.Manifold.immersionShapeOperator I J φ x (V x) u))
      (W x) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hW_norm.self_of_nhds
  have htanW : inner ℝ (V x)
      (mfderiv I J φ x (TauCeti.Manifold.immersionShapeOperator I J φ x (W x) u)) = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _)
      hV_norm.self_of_nhds
  have hpb' : mvfderiv I (fun y ↦ inner ℝ (V y) (W y)) x u =
      inner ℝ (TauCeti.Manifold.pullbackCovDeriv I J φ V x u) (W x) +
        inner ℝ (V x) (TauCeti.Manifold.pullbackCovDeriv I J φ W x u) := by
    rw [TauCeti.Manifold.pullbackCovDeriv_def, TauCeti.Manifold.pullbackCovDeriv_def]
    exact hpb
  rw [hpb', hVW_eq, hWW_eq, inner_add_left, inner_neg_left, htanV, neg_zero, zero_add,
    inner_add_right, inner_neg_right, htanW, neg_zero, zero_add]

/-- A smooth normal unit vector field `V` (`‖V y‖ = 1` near `x`) satisfies
`⟪∇^⊥_u V, V⟫ = 0`. -/
theorem inner_normalCovDeriv_self_of_norm_eq_one
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) {x : M}
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hV_norm : ∀ᶠ y in 𝓝 x, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    (hV_unit : ∀ᶠ y in 𝓝 x, ‖V y‖ = 1) (u : TangentSpace I x) :
    inner ℝ (TauCeti.Manifold.normalCovDeriv I J φ V x u) (V x) = 0 := by
  have hsq_ev : (fun y ↦ inner ℝ (V y) (V y)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hV_unit] with y hy
    rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have hderiv : mvfderiv I (fun y ↦ inner ℝ (V y) (V y)) x u = 0 := by
    rw [hsq_ev.mvfderiv_eq, mvfderiv_const, zero_apply]
  rw [mvfderiv_inner_eq_normalCovDeriv hφ hV hV hV_norm hV_norm u] at hderiv
  have hcomm : inner ℝ (V x) (TauCeti.Manifold.normalCovDeriv I J φ V x u) =
      inner ℝ (TauCeti.Manifold.normalCovDeriv I J φ V x u) (V x) := real_inner_comm _ _
  linarith

omit [I.Boundaryless] [T2Space M] in
/-- The mean curvature vector field of a smooth isometric immersion is $C^\infty$ as a section
of the pullback tangent bundle. -/
theorem contMDiff_meanCurvatureVector [J.Boundaryless] (φ : C^∞⟮I, M; J, N⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (TauCeti.Manifold.meanCurvatureVector I J φ y)) :=
  ((TauCeti.Manifold.contMDiff_tensionField φ φ.contMDiff).const_smul_section
    (a := ((Module.finrank ℝ E : ℝ)⁻¹))).congr fun y ↦
    congrArg (TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y)
      (TauCeti.Manifold.meanCurvatureVector_def (I := I) (J := J) (φ : M → N) y)

/-- At every point `x`, `meanCurvatureVector I J φ x` lies in the normal space `(range dφ_x)ᗮ`. -/
theorem meanCurvatureVector_mem_orthogonal [J.Boundaryless]
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) (x : M) :
    TauCeti.Manifold.meanCurvatureVector I J φ x ∈
      (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ := by
  rw [TauCeti.Manifold.meanCurvatureVector_def]
  exact Submodule.smul_mem _ _ (TauCeti.Manifold.tensionField_mem_orthogonal (hφ.of_le (by simp)) x)

omit [I.Boundaryless] [T2Space M] in
/-- For `dim M > 0`, harmonicity of a map is equivalent to vanishing of its mean curvature vector
field everywhere. -/
theorem isHarmonicMap_iff_meanCurvatureVector_eq_zero
    (hm : 0 < Module.finrank ℝ E) (φ : C^∞⟮I, M; J, N⟯) :
    IsHarmonicMap I J φ ↔ ∀ x : M, TauCeti.Manifold.meanCurvatureVector I J φ x = 0 := by
  have hm_ne : ((Module.finrank ℝ E : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  rw [isHarmonicMap_iff]
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨φ.contMDiff.of_le (by simp), fun x ↦ ?_⟩⟩
  · rw [TauCeti.Manifold.meanCurvatureVector_def, h.2 x, smul_zero]
  · have hx := h x
    rw [TauCeti.Manifold.meanCurvatureVector_def, smul_eq_zero] at hx
    exact hx.resolve_left hm_ne

/-- On a manifold, if `meanCurvatureVector I J φ x = 0` for all `x` when `dim M = 0`, it holds
unconditionally for every $C^2$ isometric immersion. -/
theorem meanCurvatureVector_eq_zero_of_finrank_eq_zero [J.Boundaryless]
    {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ) (hm : Module.finrank ℝ E = 0) (x : M) :
    TauCeti.Manifold.meanCurvatureVector I J φ x = 0 := by
  have hdim : Module.finrank ℝ (TangentSpace I x) = 0 := by
    rw [TauCeti.finrank_tangentSpace, hm]
  rw [TauCeti.Manifold.meanCurvatureVector_def,
    TauCeti.Manifold.tensionField_eq_sum_secondFundamentalForm hφ x
      (stdOrthonormalBasis ℝ (TangentSpace I x))]
  rw [Finset.sum_eq_zero (fun i _ ↦ Fin.elim0 (hdim ▸ i)), smul_zero]

omit [I.Boundaryless] in
/-- **Mean-curvature form of the biharmonic map equation** (`equ3`, `main.tex:58`):
for `dim M > 0`, `IsBiharmonicMapAt I J φ x` holds iff
`pullbackRoughLaplacian H x = mapCurvatureOperator H x`. -/
theorem isBiharmonicMapAt_iff_pullbackRoughLaplacian_eq_mapCurvatureOperator [T2Space N]
    (hm : 0 < Module.finrank ℝ E) (φ : C^∞⟮I, M; J, N⟯) (x : M) :
    TauCeti.Manifold.IsBiharmonicMapAt I J φ x ↔
      TauCeti.Manifold.pullbackRoughLaplacian I J φ
          (TauCeti.Manifold.meanCurvatureVector I J φ) x =
        TauCeti.Manifold.mapCurvatureOperator I J φ x
          (TauCeti.Manifold.meanCurvatureVector I J φ x) := by
  have hm_ne : ((Module.finrank ℝ E : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  have hH_eq : TauCeti.Manifold.meanCurvatureVector I J φ =
      ((Module.finrank ℝ E : ℝ)⁻¹) • tensionField I J φ :=
    funext (TauCeti.Manifold.meanCurvatureVector_def (φ : M → N))
  rw [TauCeti.Manifold.isBiharmonicMapAt_iff, TauCeti.Manifold.bitensionField_def]
  have hJ : TauCeti.Manifold.jacobiOperator I J φ
      (TauCeti.Manifold.meanCurvatureVector I J φ) x =
      ((Module.finrank ℝ E : ℝ)⁻¹) • TauCeti.Manifold.jacobiOperator I J φ (tensionField I J φ) x
    := by
    rw [hH_eq, TauCeti.Manifold.jacobiOperator_smul_const]
  conv_rhs => rw [← sub_eq_zero, ← TauCeti.Manifold.jacobiOperator_def]
  constructor
  · intro h0
    rw [hJ, h0, smul_zero]
  · intro hJ0
    rw [hJ, smul_eq_zero] at hJ0
    exact hJ0.resolve_left hm_ne

omit [I.Boundaryless] in
/-- Explicit basis expansion of `(1.3)` / `\label{equ3}`:
`-\Delta \vec{H}(x) = \sum_i R^N(e_i, \vec{H}(x)) e_i` (written with `TauCeti`'s curvature
ordering `R(u, v)w = \nabla_u \nabla_v w - \nabla_v \nabla_u w - \nabla_{[u,v]} w`). -/
theorem isBiharmonicMapAt_iff_neg_pullbackRoughLaplacian_eq_sum_curvatureTensor [T2Space N]
    (hm : 0 < Module.finrank ℝ E) (φ : C^∞⟮I, M; J, N⟯) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    TauCeti.Manifold.IsBiharmonicMapAt I J φ x ↔
      TauCeti.Manifold.pullbackRoughLaplacian I J φ
          (TauCeti.Manifold.meanCurvatureVector I J φ) x =
        -∑ i, (leviCivitaConnection J N).curvatureTensor (φ x)
          (mfderiv I J φ x (b i)) (TauCeti.Manifold.meanCurvatureVector I J φ x)
          (mfderiv I J φ x (b i)) := by
  rw [isBiharmonicMapAt_iff_pullbackRoughLaplacian_eq_mapCurvatureOperator hm φ x,
    TauCeti.Manifold.mapCurvatureOperator_eq_sum _ _ _ b]
  simp_rw [(leviCivitaConnection J N).curvatureTensor_antisymm (φ x)
      (TauCeti.Manifold.meanCurvatureVector I J φ x),
    LinearMap.neg_apply, Finset.sum_neg_distrib]

end NormalCalculus

/-! ### 3. Non-minimal locus, unit mean-curvature normal, and norm-gradient identities -/

section NonMinimalLocus

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [T2Space M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [T2Space N] in
/-- Smoothness of the squared norm `‖V y‖ ^ 2` of a smooth pullback section. -/
theorem contMDiff_norm_sq_pullback (φ : C^∞⟮I, M; J, N⟯)
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y))) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖V y‖ ^ 2) := by
  have heq : (fun y ↦ ‖V y‖ ^ 2) = fun y ↦ inner ℝ (V y) (V y) :=
    funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
  rw [heq]
  exact contMDiff_inner_pullback φ hV hV

/-- The open non-minimal locus `B = {x ∈ M | \vec{H}(x) ≠ 0}` (`main.tex:152`). -/
def nonMinimalLocus (φ : M → N) : Set M :=
  {x : M | TauCeti.Manifold.meanCurvatureVector I J φ x ≠ 0}

omit [I.Boundaryless] [T2Space M] [T2Space N] in
theorem mem_nonMinimalLocus_iff (φ : M → N) (x : M) :
    x ∈ nonMinimalLocus (I := I) (J := J) φ ↔
      TauCeti.Manifold.meanCurvatureVector I J φ x ≠ 0 :=
  Iff.rfl

omit [I.Boundaryless] [T2Space M] [T2Space N] in
/-- The non-minimal locus `B = {x ∈ M | \vec{H}(x) ≠ 0}` is open in `M`. -/
theorem isOpen_nonMinimalLocus [J.Boundaryless] (φ : C^∞⟮I, M; J, N⟯) :
    IsOpen (nonMinimalLocus (I := I) (J := J) φ) := by
  have hsq : ContMDiff I 𝓘(ℝ) ∞
      (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ ^ 2) :=
    contMDiff_norm_sq_pullback φ (contMDiff_meanCurvatureVector φ)
  have heq : nonMinimalLocus (I := I) (J := J) φ =
      (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ ^ 2) ⁻¹' {t : ℝ | t ≠ 0} := by
    ext y
    simp only [nonMinimalLocus, mem_ofPred_eq, mem_preimage, ne_eq, sq_eq_zero_iff, norm_eq_zero]
  rw [heq]
  exact isOpen_ne.preimage hsq.continuous

omit [I.Boundaryless] [T2Space M] [T2Space N] in
/-- Smoothness of `y ↦ ‖meanCurvatureVector I J φ y‖` on the open set `nonMinimalLocus φ`. -/
theorem contMDiffOn_meanCurvatureNorm [J.Boundaryless] (φ : C^∞⟮I, M; J, N⟯) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖)
      (nonMinimalLocus (I := I) (J := J) φ) := by
  have hsq : ContMDiff I 𝓘(ℝ) ∞
      (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ ^ 2) :=
    contMDiff_norm_sq_pullback φ (contMDiff_meanCurvatureVector φ)
  intro x hx
  have hx0 : ‖TauCeti.Manifold.meanCurvatureVector I J φ x‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hrt := (Real.contDiffAt_sqrt hx0).contMDiffAt.comp x (hsq x)
  have heq : (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖) =
      fun y ↦ Real.sqrt (‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ ^ 2) :=
    funext fun y ↦ (Real.sqrt_sq (norm_nonneg _)).symm
  rw [heq]
  exact hrt.contMDiffWithinAt

omit [T2Space N] in
/-- Derivative of `y ↦ ‖V y‖` along `u` at `x` where `V x ≠ 0`:
`u(‖V‖) = ⟪∇^⊥_u V, ‖V x‖⁻¹ • V x⟫`. -/
theorem mvfderiv_norm_eq_inner_normalCovDeriv
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hV_norm : ∀ y : M, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    {x : M} (hx : V x ≠ 0) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ ‖V y‖) x u =
      inner ℝ (TauCeti.Manifold.normalCovDeriv I J φ V x u) ((‖V x‖)⁻¹ • V x) := by
  have hsq : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖V y‖ ^ 2) := contMDiff_norm_sq_pullback φ hV
  have hx0 : ‖V x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hx0_sq : ‖V x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hnorm_cd : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ ‖V y‖) x := by
    have hrt := (Real.contDiffAt_sqrt hx0_sq).contMDiffAt.comp x (hsq x)
    exact hrt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg _)).symm)
  have hnorm_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ‖V y‖) x :=
    hnorm_cd.mdifferentiableAt (by simp)
  have hmul : mvfderiv I (fun y ↦ ‖V y‖ * ‖V y‖) x u =
      2 * ‖V x‖ * mvfderiv I (fun y ↦ ‖V y‖) x u := by
    rw [mvfderiv_fun_mul hnorm_md hnorm_md]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsq_eq : (fun y ↦ ‖V y‖ * ‖V y‖) = fun y ↦ inner ℝ (V y) (V y) :=
    funext fun y ↦ by rw [← sq, real_inner_self_eq_norm_sq]
  have hV_md : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x :=
    hV.mdifferentiable (by simp) x
  have hinner_d := mvfderiv_inner_eq_normalCovDeriv hφ hV_md hV_md
    (Filter.Eventually.of_forall hV_norm) (Filter.Eventually.of_forall hV_norm) u
  have hcomm : inner ℝ (V x) (TauCeti.Manifold.normalCovDeriv I J φ V x u) =
      inner ℝ (TauCeti.Manifold.normalCovDeriv I J φ V x u) (V x) := real_inner_comm _ _
  rw [← hsq_eq, hmul, hcomm] at hinner_d
  have hdiv : ‖V x‖ * mvfderiv I (fun y ↦ ‖V y‖) x u =
      inner ℝ (TauCeti.Manifold.normalCovDeriv I J φ V x u) (V x) := by
    linarith
  rw [real_inner_smul_right, ← hdiv, inv_mul_cancel_left₀ hx0]

omit [T2Space N] in
/-- Gradient of `y ↦ ‖V y‖ ^ 2` evaluated in direction `u` at `x`:
`2 ⟪∇^⊥_u V, V x⟫`. -/
theorem mvfderiv_norm_sq_eq_two_inner_normalCovDeriv
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : M, TangentSpace J (φ y)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hV_norm : ∀ᶠ y in 𝓝 x, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ ‖V y‖ ^ 2) x u =
      2 * inner ℝ (TauCeti.Manifold.normalCovDeriv I J φ V x u) (V x) := by
  have heq : (fun y ↦ ‖V y‖ ^ 2) = fun y ↦ inner ℝ (V y) (V y) :=
    funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
  have hcomm : inner ℝ (V x) (TauCeti.Manifold.normalCovDeriv I J φ V x u) =
      inner ℝ (TauCeti.Manifold.normalCovDeriv I J φ V x u) (V x) := real_inner_comm _ _
  rw [heq, mvfderiv_inner_eq_normalCovDeriv hφ hV hV hV_norm hV_norm u, hcomm]
  ring

omit [T2Space N] in
/-- On a weakly convex hypersurface of dimension `m > 0`, at every point `x` with
`meanCurvatureVector I J φ x ≠ 0`, the normalized mean curvature vector
`ν = ‖H(x)‖⁻¹ • H(x)` is the unit normal with nonnegative principal curvatures. -/
theorem nonneg_inner_secondFundamentalForm_unitMeanCurvatureNormal [J.Boundaryless]
    (hm : 0 < Module.finrank ℝ E) {φ : C^∞⟮I, M; J, N⟯}
    (hwc : IsWeaklyConvexHypersurface I J φ) {x : M}
    (hx : TauCeti.Manifold.meanCurvatureVector I J φ x ≠ 0) :
    let ν := (‖TauCeti.Manifold.meanCurvatureVector I J φ x‖)⁻¹ •
      TauCeti.Manifold.meanCurvatureVector I J φ x
    ν ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ ∧ ‖ν‖ = 1 ∧
      ∀ u : TangentSpace I x,
        0 ≤ inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ x u u) ν := by
  dsimp only
  rcases hwc with ⟨hφ, hcodim, hpt⟩
  rcases hpt x with ⟨ν₀, hν₀_mem, hν₀_norm, hν₀_pos⟩
  let Hvec := TauCeti.Manifold.meanCurvatureVector I J φ x
  let Hnorm := ‖Hvec‖
  have hH_pos : 0 < Hnorm := norm_pos_iff.mpr hx
  let ν := Hnorm⁻¹ • Hvec
  have hν_mem : ν ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ :=
    Submodule.smul_mem _ _ (meanCurvatureVector_mem_orthogonal hφ x)
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH_pos.le), inv_mul_cancel₀ hH_pos.ne']
  have hdim1 : Module.finrank ℝ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ = 1 :=
    (TauCeti.Manifold.finrank_orthogonal_range_mfderiv_eq_one_iff hφ x).mpr hcodim
  have hν_col : ν = inner ℝ ν ν₀ • ν₀ :=
    TauCeti.Manifold.eq_inner_smul_of_finrank_orthogonal_eq_one hdim1 hν₀_mem hν₀_norm hν_mem
  have hc_sq : (inner ℝ ν ν₀) ^ 2 = 1 := by
    have hnorm : ‖ν‖ ^ 2 = ‖inner ℝ ν ν₀ • ν₀‖ ^ 2 := congrArg (fun v ↦ ‖v‖ ^ 2) hν_col
    rw [hν_norm, one_pow, norm_smul, Real.norm_eq_abs, hν₀_norm, mul_one, sq_abs] at hnorm
    exact hnorm.symm
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have htrace : (Module.finrank ℝ E : ℝ) * inner ℝ Hvec ν₀ =
      ∑ i, inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ x (b i) (b i)) ν₀ := by
    rw [← sum_inner, ← TauCeti.Manifold.tensionField_eq_sum_secondFundamentalForm
      (hφ.of_le (by simp)) x b]
    dsimp only [Hvec]
    rw [TauCeti.Manifold.meanCurvatureVector_def, real_inner_smul_left, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]
  have htrace_nn : 0 ≤ (Module.finrank ℝ E : ℝ) * inner ℝ Hvec ν₀ := by
    rw [htrace]
    exact Finset.sum_nonneg fun i _ ↦ hν₀_pos (b i)
  have hm_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hm
  have hH_nn : 0 ≤ inner ℝ Hvec ν₀ := nonneg_of_mul_nonneg_right htrace_nn hm_pos
  have hinner_nn : 0 ≤ inner ℝ ν ν₀ := by
    rw [show ν = Hnorm⁻¹ • Hvec from rfl, real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.mpr hH_pos.le) hH_nn
  have hinner_eq : inner ℝ ν ν₀ = 1 := by nlinarith
  have hν_eq : ν = ν₀ := by rw [hν_col, hinner_eq, one_smul]
  refine ⟨hν_mem, hν_norm, fun u ↦ ?_⟩
  change 0 ≤ inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ x u u) ν
  rw [hν_eq]
  exact hν₀_pos u

omit [I.Boundaryless] [T2Space M] [T2Space N] in
/-- At `x ∈ nonMinimalLocus φ`, the gradient of `y ↦ ‖\vec{H}(y)‖ ^ 2` equals
`2 ‖\vec{H}(x)‖ • mgradient I (fun y ↦ ‖\vec{H}(y)‖) x`. -/
theorem mgradient_norm_sq_meanCurvature_eq_smul [J.Boundaryless]
    (φ : C^∞⟮I, M; J, N⟯) {x : M}
    (hx : x ∈ nonMinimalLocus (I := I) (J := J) φ) :
    mgradient I (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ ^ 2) x =
      (2 * ‖TauCeti.Manifold.meanCurvatureVector I J φ x‖) •
        mgradient I (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖) x := by
  have hHnorm_cd : ContMDiffWithinAt I 𝓘(ℝ) ∞
      (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖)
      (nonMinimalLocus (I := I) (J := J) φ) x :=
    contMDiffOn_meanCurvatureNorm φ x hx
  have hHnorm_md : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖) x :=
    (hHnorm_cd.contMDiffAt ((isOpen_nonMinimalLocus φ).mem_nhds hx)).mdifferentiableAt (by simp)
  apply ext_inner_right ℝ
  intro u
  rw [TauCeti.Manifold.inner_mgradient, real_inner_smul_left, TauCeti.Manifold.inner_mgradient]
  have hsq : (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ ^ 2) =
      fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ *
        ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ :=
    funext fun y ↦ sq _
  rw [hsq, mvfderiv_fun_mul hHnorm_md hHnorm_md]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

end NonMinimalLocus

end Papers.arxiv_1305_7198

end
