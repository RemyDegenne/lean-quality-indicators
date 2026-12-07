/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.MvPolynomial.Jacobian
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.RegularValue.Polynomial
public import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

import PaperLib.Geometry.RealAlgebraic.NonsingularSystemBezout
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Calculus.Morse.Generic
import TauCeti.Analysis.Calculus.TangentGraphChart
import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Topology.ConnectedComponents

/-!
# Connected-Component Bound for Compact Regular Real Hypersurfaces

This module establishes foundational results under standard Lean axioms used in the
Morse-theoretic proof of the Thom-Milnor connected-component bound:
1. Generic Morse regularity of linear height functions `x ↦ ⟪c, x⟫` on smooth real affine
   complete intersections
   (`MvPolynomial.ae_forall_isManifoldNondegenerateCriticalPoint_inner_affineZeroLocus`).
2. A connected-component upper bound for any compact regular real hypersurface `{P = 0} ⊆ ℝ^m`
   (`m ≥ 2`, `deg P ≤ 2 * k`, `k ≥ 2`) via
   `MvPolynomial.card_connectedComponents_hypersurface_le_half_prod`.

## Main declarations

- `MvPolynomial.ae_forall_isManifoldNondegenerateCriticalPoint_inner_affineZeroLocus`: for almost
  every `c : EuclideanSpace ℝ (Fin m)`, the linear functional `x ↦ ⟪c, x⟫` has only
  nondegenerate critical points on a smooth affine complete intersection.
- `MvPolynomial.card_connectedComponents_hypersurface_le_half_prod`: for `2 ≤ m`, `2 ≤ k`,
  `P.totalDegree ≤ 2 * k`, and `{P = 0}` smooth and compact,
  `Nat.card (ConnectedComponents (TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ P))) ≤
    k * (2 * k - 1) ^ (m - 1)`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff Manifold InnerProductSpace

namespace MvPolynomial
/-! ### 1. Generic Linear Morse Height Functions and Compact Regular Hypersurfaces -/

section SmoothHypersurface

/-- Local coordinate form: along a `C²` immersion `F : E → V` into a finite-dimensional real inner
product space, for almost every `c ∈ V` the linear height function `u ↦ ⟪c, F u⟫` has only
nondegenerate critical points on `U`. -/
private lemma ae_hasNondegenerateCriticalPointsOn_inner_comp
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {F : E → V} (hF : ContDiffOn ℝ 2 F U)
    (hinj : ∀ u ∈ U, Function.Injective (fderiv ℝ F u)) :
    ∀ᵐ c ∂μ, TauCeti.HasNondegenerateCriticalPointsOn (fun u ↦ ⟪c, F u⟫_ℝ) U := by
  have hloc : ∀ u₀ ∈ U, ∃ N : Set E, IsOpen N ∧ u₀ ∈ N ∧
      ∀ᵐ c ∂μ, TauCeti.HasNondegenerateCriticalPointsOn (fun u ↦ ⟪c, F u⟫_ℝ) N := by
    intro u₀ hu₀
    obtain ⟨e₀, Φ, hu₀Φ, hΦU, hΦe, hΦd, hsymm⟩ :=
      hF.exists_openPartialHomeomorph_starProjection hU one_le_two hu₀ (hinj u₀ hu₀)
    let R : Submodule ℝ V := LinearMap.range (fderiv ℝ F u₀ : E →ₗ[ℝ] V)
    let f : Rᗮ → E → ℝ :=
      fun c_perp w ↦ -⟪(c_perp : V), F (Φ.symm w) - e₀ w⟫_ℝ
    have hf : ∀ c_perp, ∀ w ∈ Φ.target, ContDiffAt ℝ 2 (Function.uncurry f) (c_perp, w) := by
      intro c_perp w hw
      have hF' : ContDiffAt ℝ 2 ((F ∘ Φ.symm) ∘ Prod.snd) (c_perp, w) :=
        ((hF.contDiffAt (hU.mem_nhds (hΦU (Φ.map_target hw)))).comp w (hsymm w hw)).comp
          (c_perp, w) contDiffAt_snd
      have hw' : ContDiffAt ℝ 2 (fun p : Rᗮ × E ↦ (e₀ p.2 : V)) (c_perp, w) :=
        (R.subtypeL.contDiff.comp e₀.contDiff).contDiffAt.comp _ contDiffAt_snd
      have hc' : ContDiffAt ℝ 2 (fun p : Rᗮ × E ↦ (p.1 : V)) (c_perp, w) :=
        Rᗮ.subtypeL.contDiff.contDiffAt.comp _ contDiffAt_fst
      exact (hc'.inner ℝ (hF'.sub hw')).neg
    borelize ((E →L[ℝ] ℝ) × Rᗮ)
    have hgood := TauCeti.ae_hasNondegenerateCriticalPointsOn_sub_prod
      (MeasureTheory.Measure.addHaar : Measure ((E →L[ℝ] ℝ) × Rᗮ)) Φ.open_target hf
    refine ⟨Φ.source, Φ.open_source, hu₀Φ, ?_⟩
    let D : R ≃L[ℝ] (E →L[ℝ] ℝ) :=
      ((InnerProductSpace.toDual ℝ R).toContinuousLinearEquiv).trans
        (e₀.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    filter_upwards [R.ae_of_ae_orthogonalProjectionOnto_prod μ
      (D.prodCongr (ContinuousLinearEquiv.refl ℝ _)) _ hgood] with c hc
    set b := R.orthogonalProjectionOnto c
    set c_perp := Rᗮ.orthogonalProjectionOnto c
    set L := D b
    have hcb : c = (b : V) + c_perp := (R.starProjection_add_starProjection_orthogonal c).symm
    have hL : ∀ w, L w = ⟪(b : V), (e₀ w : V)⟫_ℝ := fun w ↦ by
      have h : L w = InnerProductSpace.toDual ℝ R b (e₀ w) := by
        simp [L, D, -InnerProductSpace.toDual_apply_apply]
      exact h.trans (InnerProductSpace.toDual_apply_apply.trans (R.coe_inner _ _))
    simp only [ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply] at hc
    let g : E → ℝ := fun w ↦ f c_perp w - L w + 0
    have hev : ∀ u ∈ Φ.source, -⟪c, F u⟫_ℝ = g (Φ u) := by
      intro u hu
      have hFu : F u = (e₀ (Φ u) : V) + (F u - e₀ (Φ u)) := by abel
      have hmemR : (e₀ (Φ u) : V) ∈ R := (e₀ (Φ u)).2
      have hmemR_orth : F u - e₀ (Φ u) ∈ Rᗮ := by
        rw [hΦe u hu, ← R.starProjection_orthogonal_val]
        exact (Rᗮ.orthogonalProjectionOnto (F u)).2
      have h1 : ⟪(b : V), F u - e₀ (Φ u)⟫_ℝ = 0 :=
        R.inner_right_of_mem_orthogonal b.2 hmemR_orth
      have h2 : ⟪(c_perp : V), (e₀ (Φ u) : V)⟫_ℝ = 0 :=
        R.inner_left_of_mem_orthogonal hmemR c_perp.2
      have hexp : ⟪(b : V) + c_perp, (e₀ (Φ u) : V) + (F u - e₀ (Φ u))⟫_ℝ =
          ⟪(b : V), (e₀ (Φ u) : V)⟫_ℝ + ⟪(c_perp : V), F u - e₀ (Φ u)⟫_ℝ := by
        rw [inner_add_left, inner_add_right, inner_add_right, h1, h2]
        ring
      dsimp only [g, f]
      rw [Φ.left_inv hu, hL]
      calc -⟪c, F u⟫_ℝ = -⟪(b : V) + c_perp, (e₀ (Φ u) : V) + (F u - e₀ (Φ u))⟫_ℝ := by
            conv_lhs => rw [hcb, hFu]
        _ = -(⟪(b : V), (e₀ (Φ u) : V)⟫_ℝ + ⟪(c_perp : V), F u - e₀ (Φ u)⟫_ℝ) := by rw [hexp]
        _ = -⟪(c_perp : V), F u - e₀ (Φ u)⟫_ℝ - ⟪(b : V), (e₀ (Φ u) : V)⟫_ℝ + 0 := by ring
    have hneg : TauCeti.HasNondegenerateCriticalPointsOn (fun u ↦ -⟪c, F u⟫_ℝ) Φ.source :=
      TauCeti.HasNondegenerateCriticalPointsOn.of_eqOn_comp_add_const hc hΦd hev
    rw [TauCeti.hasNondegenerateCriticalPointsOn_iff] at hneg ⊢
    intro u hu hcrit
    have hd : DifferentiableAt ℝ (fun y ↦ ⟪c, F y⟫_ℝ) u := by
      have hcd : ContDiffAt ℝ 2 (fun y ↦ ⟪c, F y⟫_ℝ) u :=
        contDiffAt_const.inner ℝ (hF.contDiffAt (hU.mem_nhds (hΦU hu)))
      exact hcd.differentiableAt two_ne_zero
    have hcrit_neg : fderiv ℝ (fun y ↦ -⟪c, F y⟫_ℝ) u = 0 := by
      have hfun : (fun y ↦ -⟪c, F y⟫_ℝ) = -(fun y ↦ ⟪c, F y⟫_ℝ) := rfl
      rw [hfun, fderiv_neg, hcrit, neg_zero]
    have hnd := hneg hu hcrit_neg
    have hfun2 : (fun y ↦ ⟪c, F y⟫_ℝ) = -(fun y ↦ -⟪c, F y⟫_ℝ) := by
      ext y; simp
    rw [hfun2]
    exact hnd.neg
  choose! N hNo huN hNae using fun u (hu : u ∈ U) ↦ hloc u hu
  obtain ⟨T, hTU, hTc, hcover⟩ := TopologicalSpace.isOpen_biUnion_countable U N hNo
  filter_upwards [(ae_ball_iff hTc).2 fun x hx ↦ hNae x (hTU hx)] with c hc
  rw [TauCeti.hasNondegenerateCriticalPointsOn_iff]
  intro u hu hcrit
  have hmem : u ∈ ⋃ x ∈ T, N x := hcover ▸ Set.mem_biUnion hu (huN u hu)
  obtain ⟨x, hxT, hxN⟩ := Set.mem_iUnion₂.1 hmem
  exact TauCeti.hasNondegenerateCriticalPointsOn_iff.1 (hc x hxT) hxN hcrit

/-- Almost every linear functional `y ↦ ⟪c, y⟫` restricts to a function with only nondegenerate
critical points on a smooth real affine complete intersection. -/
theorem ae_forall_isManifoldNondegenerateCriticalPoint_inner_affineZeroLocus
    {m j : ℕ} {q : Fin j → MvPolynomial (Fin m) ℝ}
    (hp : ∀ x ∈ TauCeti.affineZeroLocus q,
      Function.Surjective (TauCeti.jacobiMatrixAt q x).mulVec) :
    let _ := TauCeti.affineZeroLocusChartedSpace hp
    ∀ᵐ c : EuclideanSpace ℝ (Fin m) ∂volume,
      ∀ x ∈ TauCeti.criticalPoints
          𝓘(ℝ, Fin (Fintype.card (Fin m) - Fintype.card (Fin j)) → ℝ)
          (fun y : TauCeti.affineZeroLocus q ↦ ⟪c, WithLp.toLp 2 (y : Fin m → ℝ)⟫_ℝ),
        TauCeti.IsManifoldNondegenerateCriticalPoint
          𝓘(ℝ, Fin (Fintype.card (Fin m) - Fintype.card (Fin j)) → ℝ)
          (fun y : TauCeti.affineZeroLocus q ↦ ⟪c, WithLp.toLp 2 (y : Fin m → ℝ)⟫_ℝ) x := by
  let _ := TauCeti.affineZeroLocusChartedSpace hp
  let dimM := Fintype.card (Fin m) - Fintype.card (Fin j)
  let I := 𝓘(ℝ, Fin dimM → ℝ)
  let M := TauCeti.affineZeroLocus q
  have _ : IsManifold I 2 M := TauCeti.isManifold_affineZeroLocus hp 2
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm
  let ι : M → EuclideanSpace ℝ (Fin m) := e ∘ Subtype.val
  have hι_c2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 2 ι :=
    e.contDiff.contMDiff.comp (TauCeti.contMDiff_coe_affineZeroLocus hp 2)
  have hι_inj : ∀ x : M, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ι x) := by
    intro x v₁ v₂ hv
    have hd : MDifferentiableAt I 𝓘(ℝ, Fin m → ℝ) (Subtype.val : M → Fin m → ℝ) x :=
      (TauCeti.contMDiff_coe_affineZeroLocus hp 2 x).mdifferentiableAt two_ne_zero
    have he_md : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin m)) e (Subtype.val x) :=
      e.contDiff.contMDiff.mdifferentiableAt two_ne_zero
    change mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (e ∘ Subtype.val) x v₁ =
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (e ∘ Subtype.val) x v₂ at hv
    rw [mfderiv_comp x he_md hd, mfderiv_eq_fderiv, e.fderiv] at hv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hv
    exact TauCeti.injective_mfderiv_coe_affineZeroLocus hp x
      ((NormedSpace.fromTangentSpace (Subtype.val x)).injective
        (Equiv.injective e ((NormedSpace.fromTangentSpace (e (Subtype.val x))).symm.injective hv)))
  have hF : ∀ x₀ z, z ∈ (extChartAt I x₀).target →
      ContDiffAt ℝ 2 (ι ∘ (extChartAt I x₀).symm) z := fun x₀ z hz ↦ by
    set ch := chartAt (Fin dimM → ℝ) x₀
    have hch : ch ∈ IsManifold.maximalAtlas I 2 M := IsManifold.chart_mem_maximalAtlas x₀
    have hy : (extChartAt I x₀).symm z ∈ ch.source := by
      have h1 := (extChartAt I x₀).map_target hz
      rwa [extChartAt_source] at h1
    have h := (TauCeti.contMDiffAt_iff_contDiffAt_comp_extend_symm hch hy).1
      (hι_c2 ((extChartAt I x₀).symm z))
    have h_eq : ch.extend I ((extChartAt I x₀).symm z) = z := by
      change (extChartAt I x₀) ((extChartAt I x₀).symm z) = z
      exact (extChartAt I x₀).right_inv hz
    rwa [h_eq] at h
  have hchart : ∀ x₀ : M, ∀ᵐ c : EuclideanSpace ℝ (Fin m) ∂volume,
      TauCeti.HasNondegenerateCriticalPointsOn
        (fun z ↦ ⟪c, (ι ∘ (extChartAt I x₀).symm) z⟫_ℝ) (extChartAt I x₀).target := fun x₀ ↦ by
    refine ae_hasNondegenerateCriticalPointsOn_inner_comp volume (isOpen_extChartAt_target x₀)
      (fun z hz ↦ (hF x₀ z hz).contDiffWithinAt) fun z hz ↦ ?_
    have hy := (extChartAt I x₀).map_target hz
    have h := TauCeti.fderiv_comp_extChartAt_symm_injective hy
      (by rw [(extChartAt I x₀).right_inv hz]; exact (hF x₀ z hz).differentiableAt two_ne_zero)
      (hι_inj _)
    rwa [(extChartAt I x₀).right_inv hz] at h
  obtain ⟨T, hTc, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (fun x : M ↦ extChartAt_source_mem_nhds (I := I) x)
  filter_upwards [(ae_ball_iff hTc).2 fun x₀ _ ↦ hchart x₀] with c hc x hx
  obtain ⟨x₀, hx₀, hxs⟩ := Set.mem_iUnion₂.1 (hcover.symm ▸ Set.mem_univ x)
  have hz := (extChartAt I x₀).map_source hxs
  have hd : DifferentiableAt ℝ ((fun y ↦ ⟪c, ι y⟫_ℝ) ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀ x) :=
    (contDiffAt_const.inner ℝ (hF x₀ _ hz)).differentiableAt two_ne_zero
  have hcrit := (TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero hxs hd).1
    (TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero.1 hx)
  exact (TauCeti.isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas x₀) (by simpa using hxs)).2
    (TauCeti.hasNondegenerateCriticalPointsOn_iff.1 (hc x₀ hx₀) hz hcrit)

private lemma totalDegree_finset_prod_le {σ ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial σ ℝ) :
    (∏ j ∈ s, g j).totalDegree ≤ ∑ j ∈ s, (g j).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Linear change of variables preserves or decreases `totalDegree`. -/
private lemma totalDegree_aeval_linear_le {m : ℕ}
    (lin : Fin m → MvPolynomial (Fin m) ℝ) (hlin : ∀ j, (lin j).totalDegree ≤ 1)
    (P : MvPolynomial (Fin m) ℝ) :
    (aeval lin P).totalDegree ≤ P.totalDegree := by
  have hsum : aeval lin P = ∑ s ∈ P.support, aeval lin (monomial s (P.coeff s)) := by
    conv_lhs => rw [P.as_sum, map_sum]
  rw [hsum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod_fintype _ _ (by simp), map_prod]
  simp only [map_pow, aeval_X]
  refine (totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finset_prod_le Finset.univ _).trans ?_
  calc ∑ j : Fin m, (lin j ^ s j).totalDegree
      ≤ ∑ j : Fin m, s j * (lin j).totalDegree := Finset.sum_le_sum fun j _ ↦ totalDegree_pow _ _
    _ ≤ ∑ j : Fin m, s j := Finset.sum_le_sum fun j _ ↦ by
        have := hlin j
        nlinarith
    _ = s.sum (fun _ e ↦ e) := (Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)).symm
    _ ≤ P.totalDegree := Finset.le_sup (f := fun t : Fin m →₀ ℕ ↦ t.sum fun _ e ↦ e) hs

/-- Second Fréchet derivative of `y ↦ eval y p` at `x` evaluated on `(w, v)`. -/
private lemma fderiv_fderiv_eval_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x w v : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ (fun y : Fin n → ℝ ↦ eval y p)) x w v =
      ∑ r : Fin n, w r * (∑ s : Fin n, eval x (pderiv s (pderiv r p)) * v s) := by
  let pr : Fin n → ((Fin n → ℝ) →L[ℝ] ℝ) := fun r ↦ ContinuousLinearMap.proj (R := ℝ) r
  have hfderiv_eq : fderiv ℝ (fun y : Fin n → ℝ ↦ eval y p) =
      fun y ↦ ∑ r : Fin n, eval y (pderiv r p) • pr r := by
    funext y
    exact (p.hasFDerivAt_eval y).fderiv
  rw [hfderiv_eq]
  have hterm : ∀ r : Fin n, HasFDerivAt
      (fun y : Fin n → ℝ ↦ eval y (pderiv r p) • pr r)
      ((fderiv ℝ (fun y ↦ eval y (pderiv r p)) x).smulRight (pr r)) x := fun r ↦ by
    have h := ((pderiv r p).hasFDerivAt_eval x).smul_const (pr r)
    rwa [← ((pderiv r p).hasFDerivAt_eval x).fderiv] at h
  have hsum : HasFDerivAt
      (fun y : Fin n → ℝ ↦ ∑ r : Fin n, eval y (pderiv r p) • pr r)
      (∑ r : Fin n, (fderiv ℝ (fun y ↦ eval y (pderiv r p)) x).smulRight (pr r)) x := by
    simpa [Finset.sum_apply] using HasFDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ hterm r
  rw [hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, pr, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have h1 : ∀ r : Fin n,
      (fderiv ℝ (fun y ↦ eval y (pderiv r p)) x) w * v r =
        ∑ s : Fin n, w s * (eval x (pderiv r (pderiv s p)) * v r) := fun r ↦ by
    rw [((pderiv r p).hasFDerivAt_eval x).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.pderiv_comm]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]

private lemma nontrivial_hypersurface_model {m : ℕ} (hm : 2 ≤ m) :
    Nontrivial (Fin (Fintype.card (Fin m) - Fintype.card (Fin 1)) → ℝ) := by
  have hpos : 1 ≤ Fintype.card (Fin m) - Fintype.card (Fin 1) := by simp; omega
  exact ⟨⟨0, 1, fun h ↦ zero_ne_one (congrFun h ⟨0, hpos⟩)⟩⟩

/-- Lifting a `C^2` ambient map `f : ℝ^m → ℝ^m` sending `{Q = 0}` into `{P = 0}` to a `C^2`
manifold map between smooth hypersurfaces `{Q = 0} → {P = 0}`. -/
private lemma contMDiff_lift_affineZeroLocus {m : ℕ} (hm : 2 ≤ m)
    (P Q : MvPolynomial (Fin m) ℝ)
    (hp : ∀ x ∈ TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ P),
      Function.Surjective (TauCeti.jacobiMatrixAt (fun _ : Fin 1 ↦ P) x).mulVec)
    (hpQ : ∀ x ∈ TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ Q),
      Function.Surjective (TauCeti.jacobiMatrixAt (fun _ : Fin 1 ↦ Q) x).mulVec)
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (hf : ContDiff ℝ 2 f)
    (hf_mem : ∀ x ∈ TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ Q),
      f x ∈ TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ P)) :
    let _ := TauCeti.affineZeroLocusChartedSpace hpQ
    let _ := TauCeti.affineZeroLocusChartedSpace hp
    ContMDiff 𝓘(ℝ, Fin (Fintype.card (Fin m) - Fintype.card (Fin 1)) → ℝ)
      𝓘(ℝ, Fin (Fintype.card (Fin m) - Fintype.card (Fin 1)) → ℝ) 2
      (fun x : TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ Q) ↦
        (⟨f x.1, hf_mem x.1 x.2⟩ : TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ P))) := by
  classical
  let _ := TauCeti.affineZeroLocusChartedSpace hpQ
  let _ := TauCeti.affineZeroLocusChartedSpace hp
  let qP : Fin 1 → MvPolynomial (Fin m) ℝ := fun _ ↦ P
  let qQ : Fin 1 → MvPolynomial (Fin m) ℝ := fun _ ↦ Q
  let M := TauCeti.affineZeroLocus qP
  let MQ := TauCeti.affineZeroLocus qQ
  let dimM := Fintype.card (Fin m) - Fintype.card (Fin 1)
  have _ : Nontrivial (Fin dimM → ℝ) := nontrivial_hypersurface_model hm
  let I := 𝓘(ℝ, Fin dimM → ℝ)
  have _ : IsManifold I 2 M := TauCeti.isManifold_affineZeroLocus hp 2
  have _ : IsManifold I 2 MQ := TauCeti.isManifold_affineZeroLocus hpQ 2
  let φ : MQ → M := fun x ↦ ⟨f x.1, hf_mem x.1 x.2⟩
  have hφ_cont : Continuous φ := (hf.continuous.comp continuous_subtype_val).subtype_mk _
  intro _ _ x
  rw [contMDiffAt_iff_target]
  refine ⟨hφ_cont.continuousAt, ?_⟩
  let y : M := φ x
  let y₀ : Fin dimM → ℝ := extChartAt I y y
  let f_y : (Fin dimM → ℝ) → (Fin m → ℝ) :=
    (Subtype.val : M → Fin m → ℝ) ∘ (extChartAt I y).symm
  have hf_y_c2 : ContDiffAt ℝ 2 f_y y₀ :=
    (TauCeti.contMDiff_coe_affineZeroLocus hp 2 y).contDiffAt_comp_extChartAt_symm
  have hf_y_inj : Function.Injective (fderiv ℝ f_y y₀) := by
    have hmf : mvfderiv I (Subtype.val : M → Fin m → ℝ) y = fderiv ℝ f_y y₀ :=
      TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm
    rw [← hmf]
    exact TauCeti.injective_mfderiv_coe_affineZeroLocus hp y
  let g_vec : Fin m → ℝ := fun l ↦ eval y.1 (pderiv l P)
  let Φ : (Fin dimM → ℝ) × ℝ → (Fin m → ℝ) := fun p ↦ f_y p.1 + p.2 • g_vec
  have hΦ_c2 : ContDiffAt ℝ 2 Φ (y₀, (0 : ℝ)) :=
    (hf_y_c2.comp (y₀, (0 : ℝ)) contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)
  let DΦ : ((Fin dimM → ℝ) × ℝ) →L[ℝ] (Fin m → ℝ) :=
    (fderiv ℝ f_y y₀).comp (ContinuousLinearMap.fst ℝ (Fin dimM → ℝ) ℝ) +
      (ContinuousLinearMap.snd ℝ (Fin dimM → ℝ) ℝ).smulRight g_vec
  have hΦ_fderiv : HasFDerivAt Φ DΦ (y₀, (0 : ℝ)) := by
    dsimp only [Φ, DΦ]
    exact ((hf_y_c2.differentiableAt two_ne_zero).hasFDerivAt.comp (y₀, (0 : ℝ))
      (hasFDerivAt_fst (p := (y₀, (0 : ℝ))))).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (y₀, (0 : ℝ)))).smul_const g_vec)
  have hDΦ_inj : Function.Injective DΦ := by
    rw [injective_iff_map_eq_zero]
    intro p hp0
    have hp0' : fderiv ℝ f_y y₀ p.1 + p.2 • g_vec = 0 := hp0
    have hmf : mvfderiv I (Subtype.val : M → Fin m → ℝ) y = fderiv ℝ f_y y₀ :=
      TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm
    have htan_ker : fderiv ℝ f_y y₀ p.1 ∈
        LinearMap.ker (TauCeti.jacobiMatrixAt qP y.1).mulVecLin := by
      rw [← TauCeti.range_mfderiv_coe_affineZeroLocus hp y]
      exact ⟨p.1, DFunLike.congr_fun hmf p.1⟩
    have hdot_tan : ∑ l : Fin m, g_vec l * (fderiv ℝ f_y y₀ p.1) l = 0 := by
      have h0 := congrFun htan_ker 0
      simpa [g_vec, qP, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        TauCeti.jacobiMatrixAt_apply] using h0
    have hdot_all : ∑ l : Fin m, g_vec l * (fderiv ℝ f_y y₀ p.1 + p.2 • g_vec) l = 0 := by
      rw [hp0']
      simp
    have hdot_split : ∑ l : Fin m, g_vec l * (fderiv ℝ f_y y₀ p.1 + p.2 • g_vec) l =
        (∑ l : Fin m, g_vec l * (fderiv ℝ f_y y₀ p.1) l) +
          p.2 * ∑ l : Fin m, (g_vec l) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdot_split, hdot_tan, zero_add, mul_eq_zero] at hdot_all
    have hg_sq_ne : ∑ l : Fin m, (g_vec l) ^ 2 ≠ 0 := by
      intro hsq0
      have hg0 : ∀ l : Fin m, g_vec l = 0 := fun l ↦
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
          hsq0 l (Finset.mem_univ l))
      obtain ⟨v, hv⟩ := hp y.1 y.2 (fun _ ↦ 1)
      have hv0 := congrFun hv 0
      simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply] at hv0
      have hsum0 : ∑ l : Fin m, g_vec l * v l = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by rw [hg0 l, zero_mul]
      have hsum0' : ∑ l : Fin m, eval y.1 (pderiv l P) * v l = 0 := hsum0
      linarith
    have hp2 : p.2 = 0 := hdot_all.resolve_right hg_sq_ne
    have hp1 : p.1 = 0 := hf_y_inj (by simpa [hp2] using hp0')
    exact Prod.ext hp1 hp2
  have hfinrank : Module.finrank ℝ ((Fin dimM → ℝ) × ℝ) = Module.finrank ℝ (Fin m → ℝ) := by
    simp [dimM]
    omega
  have hker_bot : LinearMap.ker DΦ.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hDΦ_inj
  have hrange_top : LinearMap.range DΦ.toLinearMap = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker DΦ.toLinearMap
    rw [hker_bot, finrank_bot, add_zero] at hrn
    exact hrn.trans hfinrank
  let eΦ : ((Fin dimM → ℝ) × ℝ) ≃L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearEquiv.ofBijective DΦ hker_bot hrange_top
  have hΦ_fderiv' : HasFDerivAt Φ (eΦ : ((Fin dimM → ℝ) × ℝ) →L[ℝ] (Fin m → ℝ)) (y₀, (0 : ℝ)) :=
    hΦ_fderiv
  let L := hΦ_c2.localInverse hΦ_fderiv' two_ne_zero
  have hΦ_y₀ : Φ (y₀, (0 : ℝ)) = y.1 := by
    simp [Φ, f_y, y₀]
  have hL_c2 : ContDiffAt ℝ 2 L y.1 :=
    hΦ_y₀ ▸ hΦ_c2.to_localInverse hΦ_fderiv' two_ne_zero
  have hL_left : ∀ᶠ p in 𝓝 (y₀, (0 : ℝ)), L (Φ p) = p :=
    (hΦ_c2.hasStrictFDerivAt hΦ_fderiv' two_ne_zero).eventually_left_inverse
  have hev_eq : (extChartAt I y ∘ φ) =ᶠ[𝓝 x]
      (fun z : MQ ↦ (L (f z.1)).1) := by
    have hmem_src : ∀ᶠ z in 𝓝 x, φ z ∈ (extChartAt I y).source :=
      hφ_cont.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) y)
    have ht_chart : Filter.Tendsto (fun z : MQ ↦ (extChartAt I y (φ z), (0 : ℝ)))
        (𝓝 x) (𝓝 (y₀, (0 : ℝ))) :=
      ((continuousAt_extChartAt (I := I) y).comp
        (hφ_cont.continuousAt (x := x))).prodMk tendsto_const_nhds
    filter_upwards [hmem_src, ht_chart.eventually hL_left] with z hz_src hz_left
    have hΦ_eq : Φ (extChartAt I y (φ z), (0 : ℝ)) = f z.1 := by
      simp only [Φ, f_y, Function.comp_apply, (extChartAt I y).left_inv hz_src, zero_smul,
        add_zero]
      rfl
    have hz_pair : L (Φ (extChartAt I y (φ z), (0 : ℝ))) = (extChartAt I y (φ z), (0 : ℝ)) :=
      hz_left
    rw [hΦ_eq] at hz_pair
    exact congrArg Prod.fst hz_pair.symm
  have h_rhs_c2 : ContMDiffAt I I 2 (fun z : MQ ↦ (L (f z.1)).1) x := by
    have hcomp : ContDiffAt ℝ 2 (fun u : Fin m → ℝ ↦ (L (f u)).1) x.1 :=
      contDiffAt_fst.comp x.1 (hL_c2.comp x.1 hf.contDiffAt)
    exact hcomp.contMDiffAt.comp x (TauCeti.contMDiff_coe_affineZeroLocus hpQ 2 x)
  exact h_rhs_c2.congr_of_eventuallyEq hev_eq

/-- Transfer of Morse nondegeneracy under an orthogonal coordinate change aligning `c` with the
last coordinate axis. -/
private lemma isManifoldNondegenerateCriticalPoint_coord_last_of_inner {m : ℕ}
    (hm : 2 ≤ m) {P Q : MvPolynomial (Fin m) ℝ}
    (hp : ∀ x ∈ TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ P),
      Function.Surjective (TauCeti.jacobiMatrixAt (fun _ : Fin 1 ↦ P) x).mulVec)
    (hpQ : ∀ x ∈ TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ Q),
      Function.Surjective (TauCeti.jacobiMatrixAt (fun _ : Fin 1 ↦ Q) x).mulVec)
    {c : EuclideanSpace ℝ (Fin m)} (hc_ne : c ≠ 0)
    (hc_morse : let _ := TauCeti.affineZeroLocusChartedSpace hp
      ∀ x ∈ TauCeti.criticalPoints
        𝓘(ℝ, Fin (Fintype.card (Fin m) - Fintype.card (Fin 1)) → ℝ)
        (fun y : TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ P) ↦
          ⟪c, WithLp.toLp 2 (y : Fin m → ℝ)⟫_ℝ),
        TauCeti.IsManifoldNondegenerateCriticalPoint
          𝓘(ℝ, Fin (Fintype.card (Fin m) - Fintype.card (Fin 1)) → ℝ)
          (fun y : TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ P) ↦
            ⟪c, WithLp.toLp 2 (y : Fin m → ℝ)⟫_ℝ) x)
    (eL : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    (hinner_eL : ∀ x : Fin m → ℝ, ⟪c, WithLp.toLp 2 (eL x)⟫_ℝ = ‖c‖ * x ⟨m - 1, by omega⟩)
    (heval_Q : ∀ x : Fin m → ℝ, eval x Q = eval (eL x) P) :
    let _ := TauCeti.affineZeroLocusChartedSpace hpQ
    ∀ x ∈ TauCeti.criticalPoints
      𝓘(ℝ, Fin (Fintype.card (Fin m) - Fintype.card (Fin 1)) → ℝ)
      (fun y : TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ Q) ↦ y.1 ⟨m - 1, by omega⟩),
      TauCeti.IsManifoldNondegenerateCriticalPoint
        𝓘(ℝ, Fin (Fintype.card (Fin m) - Fintype.card (Fin 1)) → ℝ)
        (fun y : TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ Q) ↦ y.1 ⟨m - 1, by omega⟩) x := by
  classical
  let _ := TauCeti.affineZeroLocusChartedSpace hp
  let _ := TauCeti.affineZeroLocusChartedSpace hpQ
  let qP : Fin 1 → MvPolynomial (Fin m) ℝ := fun _ ↦ P
  let qQ : Fin 1 → MvPolynomial (Fin m) ℝ := fun _ ↦ Q
  let M := TauCeti.affineZeroLocus qP
  let MQ := TauCeti.affineZeroLocus qQ
  let dimM := Fintype.card (Fin m) - Fintype.card (Fin 1)
  have _ : Nontrivial (Fin dimM → ℝ) := nontrivial_hypersurface_model hm
  let I := 𝓘(ℝ, Fin dimM → ℝ)
  have _ : IsManifold I 2 M := TauCeti.isManifold_affineZeroLocus hp 2
  have _ : IsManifold I 2 MQ := TauCeti.isManifold_affineZeroLocus hpQ 2
  have hmem_MQ : ∀ x : Fin m → ℝ, x ∈ MQ ↔ eL x ∈ M := fun x ↦ by
    simp only [MQ, M, qQ, qP, TauCeti.mem_affineZeroLocus, Fin.forall_fin_one, heval_Q]
  let φ : MQ → M := fun x ↦ ⟨eL x.1, (hmem_MQ x.1).mp x.2⟩
  let ψ : M → MQ := fun y ↦ ⟨eL.symm y.1,
    (hmem_MQ (eL.symm y.1)).mpr (by rw [eL.apply_symm_apply]; exact y.2)⟩
  have hψφ_id : ∀ z : MQ, ψ (φ z) = z := fun z ↦ Subtype.ext (eL.symm_apply_apply z.1)
  have hφψ_id : ∀ w : M, φ (ψ w) = w := fun w ↦ Subtype.ext (eL.apply_symm_apply w.1)
  have hφ_cont : Continuous φ := (eL.continuous.comp continuous_subtype_val).subtype_mk _
  have hψ_cont : Continuous ψ := (eL.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hφ_c2 : ContMDiff I I 2 φ :=
    contMDiff_lift_affineZeroLocus hm P Q hp hpQ eL eL.contDiff fun x hx ↦ (hmem_MQ x).mp hx
  have hψ_c2 : ContMDiff I I 2 ψ :=
    contMDiff_lift_affineZeroLocus hm Q P hpQ hp eL.symm eL.symm.contDiff fun y hy ↦
      (hmem_MQ (eL.symm y)).mpr (by rw [eL.apply_symm_apply]; exact hy)
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  let hM_fn : M → ℝ := fun y ↦ ⟪c, WithLp.toLp 2 (y : Fin m → ℝ)⟫_ℝ
  let hQ_fn : MQ → ℝ := fun x ↦ x.1 lastIdx
  have hh_rel : ∀ x : MQ, hM_fn (φ x) = ‖c‖ * hQ_fn x := fun x ↦ hinner_eL x.1
  intro _ x hx
  have hc_norm_ne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc_ne
  have hQ_eq : hQ_fn = fun z : MQ ↦ (‖c‖)⁻¹ * hM_fn (φ z) := by
    ext z
    rw [hh_rel z, inv_mul_cancel_left₀ hc_norm_ne]
  have hM_c2 : ContMDiff I 𝓘(ℝ) 2 hM_fn := by
    have heq : hM_fn = (fun v : EuclideanSpace ℝ (Fin m) ↦ ⟪c, v⟫_ℝ) ∘
        (EuclideanSpace.equiv (Fin m) ℝ).symm ∘ Subtype.val := funext fun _ ↦ rfl
    rw [heq]
    exact (contDiff_const.inner ℝ contDiff_id).contMDiff.comp
      ((EuclideanSpace.equiv (Fin m) ℝ).symm.contDiff.contMDiff.comp
        (TauCeti.contMDiff_coe_affineZeroLocus hp 2))
  have hQ_c2 : ContMDiff I 𝓘(ℝ) 2 hQ_fn := by
    rw [hQ_eq]
    exact ((contDiff_const.mul contDiff_id).contMDiff).comp (hM_c2.comp hφ_c2)
  have hdM : MDifferentiableAt I 𝓘(ℝ) hM_fn (φ x) := (hM_c2 (φ x)).mdifferentiableAt two_ne_zero
  have hdφ : MDifferentiableAt I I φ x := (hφ_c2 x).mdifferentiableAt two_ne_zero
  have hdψ : MDifferentiableAt I I ψ (φ x) := (hψ_c2 (φ x)).mdifferentiableAt two_ne_zero
  have hmf_Q : mvfderiv I hQ_fn x =
      (‖c‖)⁻¹ • ((mvfderiv I hM_fn (φ x)).comp (mfderiv I I φ x)) := by
    have h1 : mvfderiv I ((fun _ : MQ ↦ (‖c‖)⁻¹) * (hM_fn ∘ φ)) x =
        (‖c‖)⁻¹ • mvfderiv I (hM_fn ∘ φ) x := by
      have h0 := ((hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ)) (‖c‖)⁻¹ x).mul
        (hdM.comp x hdφ).hasMFDerivAt).mfderiv
      exact h0.trans ((congrArg (_ + ·) (smul_zero _)).trans (add_zero _))
    rw [hQ_eq]
    change mvfderiv I ((fun _ : MQ ↦ (‖c‖)⁻¹) * (hM_fn ∘ φ)) x = _
    rw [h1]
    ext v
    have hcomp := mfderiv_comp x hdM hdφ
    exact congrArg (fun T ↦ (‖c‖)⁻¹ * NormedSpace.fromTangentSpace _ (T v)) hcomp
  have hmf_id2 : (mfderiv I I φ x).comp (mfderiv I I ψ (φ x)) =
      ContinuousLinearMap.id ℝ (TangentSpace I (φ x)) := by
    have hx_eq : ψ (φ x) = x := hψφ_id x
    have h := mfderiv_comp (φ x) ((hφ_c2 (ψ (φ x))).mdifferentiableAt two_ne_zero) hdψ
    have hcomp_id2 : φ ∘ ψ = id := funext hφψ_id
    rw [hx_eq, hcomp_id2, mfderiv_id] at h
    exact h.symm
  have hcrit_M : φ x ∈ TauCeti.criticalPoints I hM_fn := by
    rw [TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero] at hx ⊢
    have hmx : mvfderiv I hQ_fn x = 0 := by
      ext v
      exact congrArg (NormedSpace.fromTangentSpace _) (DFunLike.congr_fun hx v)
    rw [hmf_Q] at hmx
    ext v
    have h1 := DFunLike.congr_fun hmx (mfderiv I I ψ (φ x) v)
    change (‖c‖)⁻¹ *
      (mvfderiv I hM_fn (φ x) (mfderiv I I φ x (mfderiv I I ψ (φ x) v))) = 0 at h1
    have h1' : ‖c‖ * ((‖c‖)⁻¹ * (mvfderiv I hM_fn (φ x))
        (mfderiv I I φ x (mfderiv I I ψ (φ x) v))) = ‖c‖ * 0 :=
      congrArg (‖c‖ * ·) h1
    rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hc_norm_ne, one_mul] at h1'
    have h2 : mfderiv I I φ x (mfderiv I I ψ (φ x) v) = v := congrArg (fun T ↦ T v) hmf_id2
    rw [h2] at h1'
    exact h1'
  obtain ⟨_, hM_mvf0, hM_hess_inv⟩ :=
    TauCeti.isManifoldNondegenerateCriticalPoint_iff_criticalHessian.mp (hc_morse (φ x) hcrit_M)
  let z₀ : Fin dimM → ℝ := extChartAt I x x
  let y₀ : Fin dimM → ℝ := extChartAt I (φ x) (φ x)
  let g_outer : (Fin dimM → ℝ) → ℝ := hM_fn ∘ (extChartAt I (φ x)).symm
  let g_inner : (Fin dimM → ℝ) → (Fin dimM → ℝ) :=
    (extChartAt I (φ x)) ∘ φ ∘ (extChartAt I x).symm
  have hg_outer_c2 : ContDiffAt ℝ 2 g_outer y₀ := (hM_c2 (φ x)).contDiffAt_comp_extChartAt_symm
  have hg_outer_df0 : fderiv ℝ g_outer y₀ = 0 := by
    rw [← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
    exact hM_mvf0
  have hg_inner_c2 : ContDiffAt ℝ 2 g_inner z₀ := by
    have h_comp_md : ContMDiffAt I I 2 ((extChartAt I (φ x)) ∘ φ) x :=
      ((contMDiffAt_extChartAt (I := I) (x := φ x)).of_le
        (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).comp x (hφ_c2 x)
    exact h_comp_md.contDiffAt_comp_extChartAt_symm
  have hg_inner_z₀ : g_inner z₀ = y₀ := by
    simp [g_inner, z₀, y₀]
  have hg_inner_df : fderiv ℝ g_inner z₀ = mfderiv I I φ x := by
    have h1 : mvfderiv I ((extChartAt I (φ x)) ∘ φ) x = fderiv ℝ g_inner z₀ :=
      TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm
    rw [← h1]
    change mfderiv I I ((extChartAt I (φ x)) ∘ φ) x = mfderiv I I φ x
    ext v
    have hcomp := mfderiv_comp x ((contMDiffAt_extChartAt (I := I) (x := φ x)).mdifferentiableAt
      two_ne_zero) hdφ
    have hcomp_v := DFunLike.congr_fun hcomp v
    simp only [TauCeti.mfderiv_extChartAt_eq_id] at hcomp_v
    exact hcomp_v
  have hcomp_ev : (hM_fn ∘ φ ∘ (extChartAt I x).symm) =ᶠ[𝓝 z₀] (g_outer ∘ g_inner) := by
    have hmem : ∀ᶠ u in 𝓝 z₀, φ ((extChartAt I x).symm u) ∈ (extChartAt I (φ x)).source :=
      (hφ_cont.continuousAt.comp (continuousAt_extChartAt_symm x)).preimage_mem_nhds
        (by simpa [z₀] using extChartAt_source_mem_nhds (I := I) (φ x))
    filter_upwards [hmem] with u hu
    simp only [Function.comp_apply, g_outer, g_inner, (extChartAt I (φ x)).left_inv hu]
  have h_hess_formula : ∀ v w : TangentSpace I x,
      TauCeti.criticalHessian I hQ_fn x v w =
        (‖c‖)⁻¹ * TauCeti.criticalHessian I hM_fn (φ x)
          (mfderiv I I φ x v) (mfderiv I I φ x w) := fun v w ↦ by
    let g : (Fin dimM → ℝ) → ℝ := hM_fn ∘ φ ∘ (extChartAt I x).symm
    have hg_c2 : ContDiffAt ℝ 2 g z₀ :=
      ((hM_c2.comp hφ_c2) x).contDiffAt_comp_extChartAt_symm
    have hg_ev_df : fderiv ℝ (hQ_fn ∘ (extChartAt I x).symm) =ᶠ[𝓝 z₀]
        fun u ↦ (‖c‖)⁻¹ • fderiv ℝ g u := by
      have hdiff_ev : ∀ᶠ u in 𝓝 z₀, DifferentiableAt ℝ g u :=
        (hg_c2.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mono fun u hu ↦
          hu.differentiableAt two_ne_zero
      filter_upwards [hdiff_ev] with u hu
      have hfun : hQ_fn ∘ (extChartAt I x).symm = fun y ↦ (‖c‖)⁻¹ * g y := by
        ext y; simp [hQ_eq, g]
      rw [hfun]
      exact ((hu.hasFDerivAt).const_mul (‖c‖)⁻¹).fderiv
    have hg_df_diff : DifferentiableAt ℝ (fderiv ℝ g) z₀ :=
      (hg_c2.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
    have h_const_smul : fderiv ℝ (fun u ↦ (‖c‖)⁻¹ • fderiv ℝ g u) z₀ =
        (‖c‖)⁻¹ • fderiv ℝ (fderiv ℝ g) z₀ :=
      ((hg_df_diff.hasFDerivAt).const_smul (‖c‖)⁻¹).fderiv
    rw [TauCeti.criticalHessian_def]
    let v' : Fin dimM → ℝ := v
    let w' : Fin dimM → ℝ := w
    change fderiv ℝ (fderiv ℝ (hQ_fn ∘ (extChartAt I x).symm)) z₀ v' w' = _
    rw [hg_ev_df.fderiv_eq, h_const_smul]
    simp only [smul_apply, smul_eq_mul]
    have h_inner_comp := TauCeti.fderiv_fderiv_comp_apply_of_fderiv_eq_zero
      (hg_inner_z₀.symm ▸ hg_outer_c2) hg_inner_c2 (hg_inner_z₀.symm ▸ hg_outer_df0) v' w'
    rw [hg_inner_z₀, hg_inner_df] at h_inner_comp
    have hg_snd_eq : fderiv ℝ (fderiv ℝ g) z₀ v' w' =
        fderiv ℝ (fderiv ℝ (g_outer ∘ g_inner)) z₀ v' w' := by
      have h1 : fderiv ℝ g =ᶠ[𝓝 z₀] fderiv ℝ (g_outer ∘ g_inner) := hcomp_ev.fderiv
      rw [h1.fderiv_eq]
    rw [hg_snd_eq, h_inner_comp, TauCeti.criticalHessian_def]
    rfl
  have hQ_hess_inj : Function.Injective (TauCeti.criticalHessian I hQ_fn x) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hM_v0 : TauCeti.criticalHessian I hM_fn (φ x) (mfderiv I I φ x v) = 0 := by
      ext u'
      let u : TangentSpace I x := mfderiv I I ψ (φ x) u'
      have hu_eq : mfderiv I I φ x u = u' := DFunLike.congr_fun hmf_id2 u'
      have h0 := DFunLike.congr_fun hv u
      rw [h_hess_formula v u, hu_eq] at h0
      simp only [zero_apply, mul_eq_zero, inv_eq_zero] at h0
      exact h0.resolve_left hc_norm_ne
    have hφv0 : mfderiv I I φ x v = 0 :=
      hM_hess_inv.injective (hM_v0.trans (map_zero (TauCeti.criticalHessian I hM_fn (φ x))).symm)
    have hinvL : (mfderiv I I ψ (φ x)).comp (mfderiv I I φ x) =
        ContinuousLinearMap.id ℝ (TangentSpace I x) := by
      have h := mfderiv_comp x hdψ hdφ
      have hcomp_id : ψ ∘ φ = id := funext hψφ_id
      rw [hcomp_id, mfderiv_id] at h
      exact h.symm
    have hv_eq : (v : TangentSpace I x) = mfderiv I I ψ (φ x) (mfderiv I I φ x v) :=
      (DFunLike.congr_fun hinvL v).symm
    rw [hv_eq, hφv0, map_zero]
    rfl
  have hQ_mvf0 : mvfderiv I hQ_fn x = 0 := by
    ext v
    exact congrArg (NormedSpace.fromTangentSpace _)
      (DFunLike.congr_fun (TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero.mp hx) v)
  refine TauCeti.isManifoldNondegenerateCriticalPoint_iff_criticalHessian.mpr
    ⟨hQ_c2 x, hQ_mvf0, TauCeti.criticalHessian_isInvertible_of_injective hQ_hess_inj⟩

/-- Non-vanishing of the `m × m` Jacobian determinant of `(Q, ∂_0 Q, ..., ∂_{m-2} Q)` at common
zeros whenever the last coordinate is a Morse function on `{Q = 0}`. -/
private lemma jacobianDet_ne_zero_of_isManifoldNondegenerateCriticalPoint_last {m : ℕ}
    (hm : 2 ≤ m) (Q : MvPolynomial (Fin m) ℝ)
    (hpQ : ∀ x ∈ TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ Q),
      Function.Surjective (TauCeti.jacobiMatrixAt (fun _ : Fin 1 ↦ Q) x).mulVec)
    (hQ_morse : let _ := TauCeti.affineZeroLocusChartedSpace hpQ
      ∀ x ∈ TauCeti.criticalPoints
        𝓘(ℝ, Fin (Fintype.card (Fin m) - Fintype.card (Fin 1)) → ℝ)
        (fun y : TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ Q) ↦ y.1 ⟨m - 1, by omega⟩),
        TauCeti.IsManifoldNondegenerateCriticalPoint
          𝓘(ℝ, Fin (Fintype.card (Fin m) - Fintype.card (Fin 1)) → ℝ)
          (fun y : TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ Q) ↦ y.1 ⟨m - 1, by omega⟩) x) :
    ∀ x ∈ TauCeti.affineZeroLocus (fun i : Fin m ↦
      if _hi0 : i.1 = 0 then Q else pderiv ⟨i.1 - 1, by omega⟩ Q),
      eval x (Matrix.of fun i l ↦ pderiv l
        (if _hi0 : i.1 = 0 then Q else pderiv ⟨i.1 - 1, by omega⟩ Q)).det ≠ 0 := by
  classical
  let _ := TauCeti.affineZeroLocusChartedSpace hpQ
  let qQ : Fin 1 → MvPolynomial (Fin m) ℝ := fun _ ↦ Q
  let MQ := TauCeti.affineZeroLocus qQ
  let dimM := Fintype.card (Fin m) - Fintype.card (Fin 1)
  have _ : Nontrivial (Fin dimM → ℝ) := nontrivial_hypersurface_model hm
  let I := 𝓘(ℝ, Fin dimM → ℝ)
  have _ : IsManifold I 2 MQ := TauCeti.isManifold_affineZeroLocus hpQ 2
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  let hQ_fn : MQ → ℝ := fun x ↦ x.1 lastIdx
  let G : Fin m → MvPolynomial (Fin m) ℝ := fun i ↦
    if hi0 : i.1 = 0 then Q else pderiv ⟨i.1 - 1, by omega⟩ Q
  intro x hx
  change x ∈ TauCeti.affineZeroLocus G at hx
  change eval x (Matrix.of fun i l ↦ pderiv l (G i)).det ≠ 0
  rw [TauCeti.mem_affineZeroLocus] at hx
  have hxQ : eval x Q = 0 := by
    have h0 := hx ⟨0, by omega⟩
    simpa [G] using h0
  have hx_MQ : x ∈ MQ := by
    rw [TauCeti.mem_affineZeroLocus]
    intro i; have hi := Fin.eq_zero i; subst hi; exact hxQ
  have hx_pd : ∀ r : Fin (m - 1), eval x (pderiv ⟨r.1, by omega⟩ Q) = 0 := fun r ↦ by
    have hr := hx ⟨r.1 + 1, by omega⟩
    simpa [G] using hr
  have hpd_last_ne : eval x (pderiv lastIdx Q) ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := hpQ x hx_MQ (fun _ ↦ 1)
    have hv0 := congrFun hv 0
    simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply] at hv0
    have hsum0 : ∑ l : Fin m, eval x (pderiv l Q) * v l = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hlast : l = lastIdx
      · subst hlast; rw [h0, zero_mul]
      · have hl_lt : l.1 < m - 1 := by
          have hne_val : l.1 ≠ m - 1 := fun hEq ↦ hlast (Fin.ext hEq)
          omega
        rw [hx_pd ⟨l.1, hl_lt⟩, zero_mul]
    linarith
  have hx_crit : (⟨x, hx_MQ⟩ : MQ) ∈ TauCeti.criticalPoints I hQ_fn := by
    rw [TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero]
    ext v
    have hval_c2 : ContMDiff I 𝓘(ℝ, Fin m → ℝ) 2 (Subtype.val : MQ → Fin m → ℝ) :=
      TauCeti.contMDiff_coe_affineZeroLocus hpQ 2
    have hcomp := mfderiv_comp (I := I) (I' := 𝓘(ℝ, Fin m → ℝ)) (I'' := 𝓘(ℝ))
      (⟨x, hx_MQ⟩ : MQ) ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
        lastIdx).differentiableAt.mdifferentiableAt)
      ((hval_c2 ⟨x, hx_MQ⟩).mdifferentiableAt two_ne_zero)
    have h1 := congrArg (fun T ↦ NormedSpace.fromTangentSpace (hQ_fn ⟨x, hx_MQ⟩) (T v)) hcomp
    change NormedSpace.fromTangentSpace (hQ_fn ⟨x, hx_MQ⟩)
      ((mfderiv I 𝓘(ℝ) hQ_fn ⟨x, hx_MQ⟩) v) = _ at h1
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1
    simp only [ContinuousLinearMap.proj_apply] at h1
    let dt : Fin m → ℝ := (mfderiv I 𝓘(ℝ, Fin m → ℝ) (Subtype.val : MQ → Fin m → ℝ) ⟨x, hx_MQ⟩) v
    have hdt_ker : dt ∈ LinearMap.ker (TauCeti.jacobiMatrixAt (fun _ : Fin 1 ↦ Q) x).mulVecLin := by
      rw [← TauCeti.range_mfderiv_coe_affineZeroLocus hpQ ⟨x, hx_MQ⟩]
      exact ⟨v, rfl⟩
    have hrow0 := congrFun hdt_ker 0
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      TauCeti.jacobiMatrixAt_apply, Pi.zero_apply] at hrow0
    have hsum_eq : ∑ l : Fin m, eval x (pderiv l Q) * dt l =
        eval x (pderiv lastIdx Q) * dt lastIdx := by
      rw [Finset.sum_eq_single lastIdx]
      · intro l _ hl
        have hl_lt : l.1 < m - 1 := by
          have hne_val : l.1 ≠ m - 1 := fun hEq ↦ hl (Fin.ext hEq)
          omega
        rw [hx_pd ⟨l.1, hl_lt⟩, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ lastIdx)).elim
    rw [hsum_eq, mul_eq_zero] at hrow0
    have hdt_last : dt lastIdx = 0 := hrow0.resolve_left hpd_last_ne
    change (mfderiv I 𝓘(ℝ) hQ_fn ⟨x, hx_MQ⟩) v = 0
    exact h1.trans hdt_last
  have hx_nd := hQ_morse ⟨x, hx_MQ⟩ hx_crit
  let JG : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i l ↦ eval x (pderiv l (G i))
  have hdet_eq : eval x (Matrix.of fun i l ↦ pderiv l (G i)).det = JG.det := by
    rw [RingHom.map_det]
    rfl
  rw [hdet_eq]
  have hmul_inj : Function.Injective JG.mulVec := by
    have hlin : Function.Injective JG.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have hw0 := congrFun hw ⟨0, by omega⟩
      simp only [JG, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, G,
        ↓reduceDIte, Pi.zero_apply] at hw0
      have hsum0 : ∑ l : Fin m, eval x (pderiv l Q) * w l =
          eval x (pderiv lastIdx Q) * w lastIdx := by
        rw [Finset.sum_eq_single lastIdx]
        · intro l _ hl
          have hl_lt : l.1 < m - 1 := by
            have hne_val : l.1 ≠ m - 1 := fun hEq ↦ hl (Fin.ext hEq)
            omega
          rw [hx_pd ⟨l.1, hl_lt⟩, zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ lastIdx)).elim
      rw [hsum0, mul_eq_zero] at hw0
      have hw_last : w lastIdx = 0 := hw0.resolve_left hpd_last_ne
      have hw_ker : w ∈ LinearMap.ker (TauCeti.jacobiMatrixAt (fun _ : Fin 1 ↦ Q) x).mulVecLin := by
        ext i; have hi := Fin.eq_zero i; subst hi
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
          TauCeti.jacobiMatrixAt_apply, Pi.zero_apply]
        rw [hsum0, hw_last, mul_zero]
      have hw_range : w ∈ (mfderiv I 𝓘(ℝ, Fin m → ℝ)
          (Subtype.val : MQ → Fin m → ℝ) ⟨x, hx_MQ⟩).range := by
        rw [TauCeti.range_mfderiv_coe_affineZeroLocus hpQ ⟨x, hx_MQ⟩]
        exact hw_ker
      obtain ⟨w_tan, hw_tan⟩ := hw_range
      let c_inv : ℝ := (eval x (pderiv lastIdx Q))⁻¹
      let LagPoly : MvPolynomial (Fin m) ℝ := X lastIdx - C c_inv * Q
      let Lag : (Fin m → ℝ) → ℝ := fun y ↦ eval y LagPoly
      have hLag_fderiv0 : fderiv ℝ Lag x = 0 := by
        rw [(LagPoly.hasFDerivAt_eval x).fderiv]
        ext y
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, zero_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hpd_lag : eval x (pderiv l LagPoly) = 0 := by
          simp only [LagPoly, map_sub, pderiv_X, Pi.single_apply, Derivation.leibniz, pderiv_C,
            smul_eq_mul, mul_zero, add_zero, eval_C, map_mul]
          by_cases hl : l = lastIdx
          · subst hl
            simp [c_inv, inv_mul_cancel₀ hpd_last_ne]
          · have hl_lt : l.1 < m - 1 := by
              have hne_val : l.1 ≠ m - 1 := fun hEq ↦ hl (Fin.ext hEq)
              omega
            simp [Ne.symm hl, hx_pd ⟨l.1, hl_lt⟩]
        rw [hpd_lag, zero_mul]
      have hLag_c2 : ContDiff ℝ 2 Lag :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()).contDiff.comp
          ((TauCeti.analyticOnNhd_eval_family (fun _ : Unit ↦ LagPoly)).contDiff
            (n := (2 : ℕ))))
      have hval_c2 : ContMDiff I 𝓘(ℝ, Fin m → ℝ) 2 (Subtype.val : MQ → Fin m → ℝ) :=
        TauCeti.contMDiff_coe_affineZeroLocus hpQ 2
      have hhess_zero : ∀ u_tan : TangentSpace I (⟨x, hx_MQ⟩ : MQ),
          TauCeti.criticalHessian I hQ_fn ⟨x, hx_MQ⟩ u_tan w_tan = 0 := by
        intro u_tan
        let ψ := extChartAt I (⟨x, hx_MQ⟩ : MQ)
        have hcomp_eq : hQ_fn ∘ ψ.symm = Lag ∘ (Subtype.val ∘ ψ.symm) := by
          funext z
          simp only [Function.comp_apply, hQ_fn, Lag, LagPoly, map_sub, eval_X, map_mul, eval_C]
          have hQz : eval (ψ.symm z).1 Q = 0 := by
            have h := (TauCeti.mem_affineZeroLocus.mp (ψ.symm z).2) 0
            simpa [qQ] using h
          rw [hQz, mul_zero, sub_zero]
        have hψ_c2 : ContDiffAt ℝ 2 ((Subtype.val : MQ → Fin m → ℝ) ∘ ψ.symm) (ψ ⟨x, hx_MQ⟩) := by
          have h2 := (contMDiffAt_iff.mp (hval_c2 ⟨x, hx_MQ⟩)).2
          rw [modelWithCornersSelf_coe, Set.range_id] at h2
          exact h2.contDiffAt Filter.univ_mem
        have hψ_x : ((Subtype.val : MQ → Fin m → ℝ) ∘ ψ.symm) (ψ ⟨x, hx_MQ⟩) = x := by
          simp [ψ]
        let du : Fin m → ℝ :=
          (mfderiv I 𝓘(ℝ, Fin m → ℝ) (Subtype.val : MQ → Fin m → ℝ) ⟨x, hx_MQ⟩) u_tan
        have hval_df : ∀ s : Fin dimM → ℝ,
            fderiv ℝ ((Subtype.val : MQ → Fin m → ℝ) ∘ ψ.symm) (ψ ⟨x, hx_MQ⟩) s =
              ((mfderiv I 𝓘(ℝ, Fin m → ℝ) (Subtype.val : MQ → Fin m → ℝ) ⟨x, hx_MQ⟩) s :
                Fin m → ℝ) := fun s ↦ by
          have hmf := TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm
            (f := (Subtype.val : MQ → Fin m → ℝ)) (I := I) (x := ⟨x, hx_MQ⟩)
          exact (congrArg (fun T ↦ T s) hmf).symm
        have hch := TauCeti.fderiv_fderiv_comp_apply_of_fderiv_eq_zero
          (hψ_x.symm ▸ hLag_c2.contDiffAt) hψ_c2 (hψ_x.symm ▸ hLag_fderiv0) u_tan w_tan
        rw [hψ_x] at hch
        rw [TauCeti.criticalHessian_def]
        change fderiv ℝ (fderiv ℝ (hQ_fn ∘ ψ.symm)) (ψ ⟨x, hx_MQ⟩) u_tan w_tan = 0
        rw [hcomp_eq, hch, hval_df u_tan, hval_df w_tan]
        have hw_eq : ((mfderiv I 𝓘(ℝ, Fin m → ℝ) (Subtype.val : MQ → Fin m → ℝ) ⟨x, hx_MQ⟩) w_tan :
            Fin m → ℝ) = w := hw_tan
        change fderiv ℝ (fderiv ℝ Lag) x du
          ((mfderiv I 𝓘(ℝ, Fin m → ℝ) (Subtype.val : MQ → Fin m → ℝ) ⟨x, hx_MQ⟩) w_tan :
            Fin m → ℝ) = 0
        rw [hw_eq, fderiv_fderiv_eval_apply LagPoly x du w]
        have hdu_ker :
            du ∈ LinearMap.ker (TauCeti.jacobiMatrixAt (fun _ : Fin 1 ↦ Q) x).mulVecLin := by
          rw [← TauCeti.range_mfderiv_coe_affineZeroLocus hpQ ⟨x, hx_MQ⟩]
          exact ⟨u_tan, rfl⟩
        have hdu_last : du lastIdx = 0 := by
          have hr0 := congrFun hdu_ker 0
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
            TauCeti.jacobiMatrixAt_apply, Pi.zero_apply] at hr0
          have hsum_eq : ∑ l : Fin m, eval x (pderiv l Q) * du l =
              eval x (pderiv lastIdx Q) * du lastIdx := by
            rw [Finset.sum_eq_single lastIdx]
            · intro l _ hl
              have hl_lt : l.1 < m - 1 := by
                have hne_val : l.1 ≠ m - 1 := fun hEq ↦ hl (Fin.ext hEq)
                omega
              rw [hx_pd ⟨l.1, hl_lt⟩, zero_mul]
            · intro hmem; exact (hmem (Finset.mem_univ lastIdx)).elim
          rw [hsum_eq, mul_eq_zero] at hr0
          exact hr0.resolve_left hpd_last_ne
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr : r = lastIdx
        · subst hr; rw [hdu_last, zero_mul]
        · have hr_lt : r.1 < m - 1 := by
            have hne_val : r.1 ≠ m - 1 := fun hEq ↦ hr (Fin.ext hEq)
            omega
          have hrow_r := congrFun hw ⟨r.1 + 1, by omega⟩
          simp only [JG, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, G,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
            Pi.zero_apply] at hrow_r
          have hpd2 : ∑ s : Fin m, eval x (pderiv s (pderiv r LagPoly)) * w s = 0 := by
            have hterm : ∀ s : Fin m,
                eval x (pderiv s (pderiv r LagPoly)) * w s =
                  -c_inv * (eval x (pderiv s (pderiv r Q)) * w s) := fun s ↦ by
              simp only [LagPoly, map_sub, pderiv_X, Pi.single_apply, Ne.symm hr, ↓reduceIte,
                Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero, map_mul, eval_C]
              rw [map_zero, (eval x).map_zero, zero_sub, neg_mul]
              ring
            simp_rw [hterm, ← Finset.mul_sum, hrow_r, mul_zero]
          rw [hpd2, mul_zero]
      have hw_tan_zero : w_tan = 0 := by
        have hinv := hx_nd.isInvertible_criticalHessian
        have hlin_zero : TauCeti.criticalHessian I hQ_fn ⟨x, hx_MQ⟩ w_tan = 0 := by
          ext u_tan
          have hQ_c2 : ContMDiff I 𝓘(ℝ) 2 hQ_fn :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
              lastIdx).contDiff.contMDiff).comp hval_c2
          rw [TauCeti.criticalHessian_apply_swap (hQ_c2 ⟨x, hx_MQ⟩) w_tan u_tan]
          exact hhess_zero u_tan
        exact hinv.injective (by rw [hlin_zero, map_zero])
      rw [← hw_tan, hw_tan_zero, map_zero]
      rfl
    exact hlin
  exact (Matrix.isUnit_iff_isUnit_det JG |>.mp
    (Matrix.mulVec_injective_iff_isUnit.mp hmul_inj)).ne_zero

/-- **Connected-component bound for a compact regular hypersurface `{P = 0} ⊆ ℝ^m`**: if `2 ≤ m`,
`2 ≤ k`, `P.totalDegree ≤ 2 * k`, `P` has surjective gradient at every zero, and `{P = 0}` is
compact, then `Nat.card (ConnectedComponents {P = 0}) ≤ k * (2 * k - 1) ^ (m - 1)`. -/
theorem card_connectedComponents_hypersurface_le_half_prod {m k : ℕ}
    (hm : 2 ≤ m) (hk : 2 ≤ k) (P : MvPolynomial (Fin m) ℝ)
    (hP_deg : P.totalDegree ≤ 2 * k)
    (hp : ∀ x ∈ TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ P),
      Function.Surjective (TauCeti.jacobiMatrixAt (fun _ : Fin 1 ↦ P) x).mulVec)
    (hM_compact : IsCompact (TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ P))) :
    Nat.card (ConnectedComponents (TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ P))) ≤
      k * (2 * k - 1) ^ (m - 1) := by
  classical
  let qP : Fin 1 → MvPolynomial (Fin m) ℝ := fun _ ↦ P
  let M := TauCeti.affineZeroLocus qP
  rcases isEmpty_or_nonempty M with hM_empty | ⟨x_base, hx_base⟩
  · have _ : IsEmpty (ConnectedComponents M) := Quotient.instIsEmpty
    change Nat.card (ConnectedComponents M) ≤ _
    simp
  let _ := TauCeti.affineZeroLocusChartedSpace hp
  let dimM := Fintype.card (Fin m) - Fintype.card (Fin 1)
  have _ : Nontrivial (Fin dimM → ℝ) := nontrivial_hypersurface_model hm
  let I := 𝓘(ℝ, Fin dimM → ℝ)
  have _ : IsManifold I 2 M := TauCeti.isManifold_affineZeroLocus hp 2
  have hae := ae_forall_isManifoldNondegenerateCriticalPoint_inner_affineZeroLocus hp
  have hne_c : ({c : EuclideanSpace ℝ (Fin m) |
      ∀ x ∈ TauCeti.criticalPoints I (fun y : M ↦ ⟪c, WithLp.toLp 2 (y : Fin m → ℝ)⟫_ℝ),
        TauCeti.IsManifoldNondegenerateCriticalPoint I
          (fun y : M ↦ ⟪c, WithLp.toLp 2 (y : Fin m → ℝ)⟫_ℝ) x}).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hcompl : ({c : EuclideanSpace ℝ (Fin m) |
        ∀ x ∈ TauCeti.criticalPoints I (fun y : M ↦ ⟪c, WithLp.toLp 2 (y : Fin m → ℝ)⟫_ℝ),
          TauCeti.IsManifoldNondegenerateCriticalPoint I
            (fun y : M ↦ ⟪c, WithLp.toLp 2 (y : Fin m → ℝ)⟫_ℝ) x})ᶜ = Set.univ := by
      rw [h, Set.compl_empty]
    have hvol0 : volume (Set.univ : Set (EuclideanSpace ℝ (Fin m))) = 0 := by
      rw [← hcompl]; exact ae_iff.mp hae
    exact (NeZero.ne (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (Measure.measure_univ_eq_zero.mp hvol0)
  obtain ⟨c, hc_morse⟩ := hne_c
  have hc_ne : c ≠ 0 := by
    intro hc0
    subst hc0
    have hzero_fn : (fun y : M ↦ ⟪(0 : EuclideanSpace ℝ (Fin m)),
        WithLp.toLp 2 (y : Fin m → ℝ)⟫_ℝ) = fun _ ↦ 0 := by
      ext y; simp
    let xb : M := ⟨x_base, hx_base⟩
    have hcrit0 : xb ∈ TauCeti.criticalPoints I
        (fun y : M ↦ ⟪(0 : EuclideanSpace ℝ (Fin m)), WithLp.toLp 2 (y : Fin m → ℝ)⟫_ℝ) := by
      rw [hzero_fn, TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero]
      exact mfderiv_const
    have hnd0 := hc_morse xb hcrit0
    have hhess0 : TauCeti.criticalHessian I
        (fun y : M ↦ ⟪(0 : EuclideanSpace ℝ (Fin m)), WithLp.toLp 2 (y : Fin m → ℝ)⟫_ℝ) xb = 0 := by
      rw [hzero_fn, TauCeti.criticalHessian_def]
      change fderiv ℝ (fderiv ℝ (fun _ : Fin dimM → ℝ ↦ (0 : ℝ))) _ = 0
      simp
    exact hnd0.criticalHessian_ne_zero hhess0
  let u_vec : EuclideanSpace ℝ (Fin m) := (‖c‖)⁻¹ • c
  have hu_norm : ‖u_vec‖ = 1 := norm_smul_inv_norm hc_ne
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  let v0 : Fin m → EuclideanSpace ℝ (Fin m) := fun _ ↦ u_vec
  let s0 : Finset (Fin m) := {lastIdx}
  have horth_single : Orthonormal ℝ (s0.restrict v0) :=
    orthonormal_iff_ite.mpr fun i j ↦ by
      have hij : i = j := Subtype.ext ((Finset.mem_singleton.mp i.2).trans
        (Finset.mem_singleton.mp j.2).symm)
      subst hij
      simp [v0, hu_norm]
  obtain ⟨b, hb_ext⟩ := horth_single.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace_fin.trans (Fintype.card_fin m).symm)
  have hb_last : b lastIdx = u_vec := hb_ext lastIdx (Finset.mem_singleton_self lastIdx)
  let O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := b.repr.symm
  have hO_last : O (EuclideanSpace.single lastIdx 1) = u_vec := by
    dsimp only [O]
    rw [OrthonormalBasis.repr_symm_single, hb_last]
  let eL : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.trans
      (O.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin m) ℝ))
  have heL_apply : ∀ x : Fin m → ℝ,
      WithLp.toLp 2 (eL x) = O (WithLp.toLp 2 x) := fun _ ↦ rfl
  have hinner_eL : ∀ x : Fin m → ℝ,
      ⟪c, WithLp.toLp 2 (eL x)⟫_ℝ = ‖c‖ * x lastIdx := by
    intro x
    have hc_eq : c = ‖c‖ • u_vec := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hc_ne) c).symm
    conv_lhs =>
      rw [heL_apply, hc_eq, ← hO_last, inner_smul_left, O.inner_map_map,
        EuclideanSpace.inner_single_left]
    simp
  let lin : Fin m → MvPolynomial (Fin m) ℝ :=
    fun j ↦ ∑ l : Fin m, C (eL (Pi.single l 1) j) * X l
  have hlin_deg : ∀ j, (lin j).totalDegree ≤ 1 := fun j ↦ by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ ↦ ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
  have heval_lin : ∀ (x : Fin m → ℝ) (j : Fin m), eval x (lin j) = eL x j := by
    intro x j
    simp only [lin, map_sum, map_mul, eval_C, eval_X]
    have hx_sum : x = ∑ l : Fin m, x l • Pi.single l 1 := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx_sum, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  let Q : MvPolynomial (Fin m) ℝ := aeval lin P
  have hQ_deg : Q.totalDegree ≤ 2 * k := (totalDegree_aeval_linear_le lin hlin_deg P).trans hP_deg
  have heval_Q : ∀ x : Fin m → ℝ, eval x Q = eval (eL x) P := fun x ↦ by
    dsimp only [Q]
    rw [aeval_def, eval_eval₂]
    have hring : (eval x).comp (algebraMap ℝ (MvPolynomial (Fin m) ℝ)) = RingHom.id ℝ :=
      RingHom.ext fun r ↦ eval_C r
    have hfun : (fun j ↦ eval x (lin j)) = eL x := funext (heval_lin x)
    rw [hring, hfun]
    rfl
  let qQ : Fin 1 → MvPolynomial (Fin m) ℝ := fun _ ↦ Q
  let MQ := TauCeti.affineZeroLocus qQ
  have hmem_MQ : ∀ x : Fin m → ℝ, x ∈ MQ ↔ eL x ∈ M := fun x ↦ by
    simp only [MQ, M, qQ, qP, TauCeti.mem_affineZeroLocus, Fin.forall_fin_one, heval_Q]
  have hpQ : ∀ x ∈ MQ, Function.Surjective (TauCeti.jacobiMatrixAt qQ x).mulVec := by
    intro x hx
    rw [← TauCeti.surjective_fderiv_eval_family_iff]
    have hfun : (fun y : Fin m → ℝ ↦ fun i : Fin 1 ↦ eval y (qQ i)) =
        (fun z : Fin m → ℝ ↦ fun i : Fin 1 ↦ eval z (qP i)) ∘ eL := by
      ext y i
      simp only [Function.comp_apply, qQ, qP, heval_Q]
    have hdiff_qP : Differentiable ℝ (fun z : Fin m → ℝ ↦ fun i : Fin 1 ↦ eval z (qP i)) :=
      ((TauCeti.analyticOnNhd_eval_family qP).contDiff (n := (⊤ : ℕ∞ω))).differentiable (by simp)
    rw [hfun, fderiv_comp x (hdiff_qP _) eL.differentiableAt, eL.fderiv]
    have hsurjP := (TauCeti.surjective_fderiv_eval_family_iff qP (eL x)).mpr
      (hp (eL x) ((hmem_MQ x).mp hx))
    exact hsurjP.comp eL.surjective
  let _ := TauCeti.affineZeroLocusChartedSpace hpQ
  have _ : IsManifold I 2 MQ := TauCeti.isManifold_affineZeroLocus hpQ 2
  have _ : LocallyConnectedSpace MQ := ChartedSpace.locallyConnectedSpace (Fin dimM → ℝ) MQ
  let eMQ : MQ ≃ₜ M :=
    { toFun := fun x ↦ ⟨eL x.1, (hmem_MQ x.1).mp x.2⟩
      invFun := fun y ↦ ⟨eL.symm y.1,
        (hmem_MQ (eL.symm y.1)).mpr (by rw [eL.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (eL.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eL.apply_symm_apply y.1)
      continuous_toFun := (eL.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (eL.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hMQ_compact : CompactSpace MQ := by
    rw [← isCompact_univ_iff]
    have huniv : (Set.univ : Set MQ) = eMQ.symm '' (Set.univ : Set M) :=
      (Set.image_univ.trans eMQ.symm.surjective.range_eq).symm
    rw [huniv]
    have hM_univ : IsCompact (Set.univ : Set M) := isCompact_iff_isCompact_univ.mp hM_compact
    exact hM_univ.image eMQ.symm.continuous
  let hQ_fn : MQ → ℝ := fun x ↦ x.1 lastIdx
  have hQ_morse : ∀ x ∈ TauCeti.criticalPoints I hQ_fn,
      TauCeti.IsManifoldNondegenerateCriticalPoint I hQ_fn x :=
    isManifoldNondegenerateCriticalPoint_coord_last_of_inner hm hp hpQ
      hc_ne hc_morse eL hinner_eL heval_Q
  let G : Fin m → MvPolynomial (Fin m) ℝ := fun i ↦
    if hi0 : i.1 = 0 then Q else pderiv ⟨i.1 - 1, by omega⟩ Q
  let δ_deg : Fin m → ℕ := fun i ↦ if i.1 = 0 then 2 * k else 2 * k - 1
  have hG_deg : ∀ j : Fin m, (G j).totalDegree ≤ δ_deg j := by
    intro j
    dsimp only [G, δ_deg]
    split_ifs with hj0
    · exact hQ_deg
    · have hpd := MvPolynomial.totalDegree_pderiv_le ⟨j.1 - 1, by omega⟩ Q
      omega
  have hG_det : ∀ x ∈ TauCeti.affineZeroLocus G,
      eval x (Matrix.of fun i l ↦ pderiv l (G i)).det ≠ 0 :=
    jacobianDet_ne_zero_of_isManifoldNondegenerateCriticalPoint_last hm Q hpQ hQ_morse
  obtain ⟨_, hbezout⟩ := card_commonZeros_le_prod_of_jacobianDet_ne_zero G δ_deg hG_deg hG_det
  have hprod_eq : ∏ j : Fin m, δ_deg j = 2 * (k * (2 * k - 1) ^ (m - 1)) := by
    have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel (by omega)
    rw [← Fin.prod_congr' δ_deg hm1, Fin.prod_univ_succ]
    simp only [δ_deg, Fin.val_cast, Fin.val_zero, Fin.val_succ, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, Finset.prod_const, Finset.card_fin]
    ring
  rw [hprod_eq] at hbezout
  have hQ_cont : Continuous hQ_fn :=
    (continuous_apply lastIdx).comp continuous_subtype_val
  have hex_minmax : ∀ C : ConnectedComponents MQ,
      ∃ (y_min y_max : MQ),
        ConnectedComponents.mk y_min = C ∧ ConnectedComponents.mk y_max = C ∧
        y_min ≠ y_max ∧
        y_min.1 ∈ TauCeti.affineZeroLocus G ∧ y_max.1 ∈ TauCeti.affineZeroLocus G := by
    intro C
    obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe C
    let K_C : Set MQ := connectedComponent x₀
    have hKC_ne : K_C.Nonempty := ⟨x₀, mem_connectedComponent⟩
    have hKC_compact : IsCompact K_C := isClosed_connectedComponent.isCompact
    obtain ⟨y_min, hy_min_mem, hy_min_le⟩ :=
      hKC_compact.exists_isMinOn hKC_ne hQ_cont.continuousOn
    obtain ⟨y_max, hy_max_mem, hy_max_ge⟩ :=
      hKC_compact.exists_isMaxOn hKC_ne hQ_cont.continuousOn
    have hmin_cc : ConnectedComponents.mk y_min = ConnectedComponents.mk x₀ :=
      ConnectedComponents.coe_eq_coe'.mpr hy_min_mem
    have hmax_cc : ConnectedComponents.mk y_max = ConnectedComponents.mk x₀ :=
      ConnectedComponents.coe_eq_coe'.mpr hy_max_mem
    have hmin_crit : y_min ∈ TauCeti.criticalPoints I hQ_fn :=
      (hy_min_le.isLocalMin (isOpen_connectedComponent.mem_nhds hy_min_mem)).mem_criticalPoints
    have hmax_crit : y_max ∈ TauCeti.criticalPoints I hQ_fn :=
      (hy_max_ge.isLocalMax (isOpen_connectedComponent.mem_nhds hy_max_mem)).mem_criticalPoints
    have hne : y_min ≠ y_max := by
      intro heq
      have hconst : ∀ z ∈ K_C, hQ_fn z = hQ_fn y_min := fun z hz ↦
        le_antisymm (heq ▸ hy_max_ge hz) (hy_min_le hz)
      have hev_const : hQ_fn =ᶠ[𝓝 y_min] fun _ ↦ hQ_fn y_min :=
        Filter.eventuallyEq_of_mem (isOpen_connectedComponent.mem_nhds hy_min_mem) hconst
      have hhess0 : TauCeti.criticalHessian I hQ_fn y_min = 0 := by
        rw [TauCeti.criticalHessian_congr_of_eventuallyEq hev_const, TauCeti.criticalHessian_def]
        change fderiv ℝ (fderiv ℝ (fun _ : Fin dimM → ℝ ↦ hQ_fn y_min)) _ = 0
        simp
      exact (hQ_morse y_min hmin_crit).criticalHessian_ne_zero hhess0
    have hval_c2 : ContMDiff I 𝓘(ℝ, Fin m → ℝ) 2 (Subtype.val : MQ → Fin m → ℝ) :=
      TauCeti.contMDiff_coe_affineZeroLocus hpQ 2
    have hcrit_in_G : ∀ y : MQ, y ∈ TauCeti.criticalPoints I hQ_fn →
        y.1 ∈ TauCeti.affineZeroLocus G := by
      intro y hy
      rw [TauCeti.mem_affineZeroLocus]
      intro j
      by_cases hj0 : j.1 = 0
      · simp only [G, hj0, ↓reduceDIte]
        have h := (TauCeti.mem_affineZeroLocus.mp y.2) 0
        simpa [qQ] using h
      · simp only [G, hj0, ↓reduceDIte]
        have hval_c2 : ContMDiff I 𝓘(ℝ, Fin m → ℝ) 2 (Subtype.val : MQ → Fin m → ℝ) :=
          TauCeti.contMDiff_coe_affineZeroLocus hpQ 2
        let v_r : Fin m → ℝ :=
          fun l ↦ if l = ⟨j.1 - 1, by omega⟩ then eval y.1 (pderiv lastIdx Q)
                  else if l = lastIdx then -eval y.1 (pderiv ⟨j.1 - 1, by omega⟩ Q)
                  else 0
        have hv_ker : v_r ∈ LinearMap.ker (TauCeti.jacobiMatrixAt qQ y.1).mulVecLin := by
          ext i; have hi := Fin.eq_zero i; subst hi
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
            TauCeti.jacobiMatrixAt_apply, qQ, Pi.zero_apply]
          have hne_idx : (⟨j.1 - 1, by omega⟩ : Fin m) ≠ lastIdx := by
            intro hEq
            have := congrArg Fin.val hEq
            simp only [lastIdx] at this
            omega
          have hsum_pair : ∑ l : Fin m, eval y.1 (pderiv l Q) * v_r l =
              eval y.1 (pderiv ⟨j.1 - 1, by omega⟩ Q) * eval y.1 (pderiv lastIdx Q) +
                eval y.1 (pderiv lastIdx Q) * (-eval y.1 (pderiv ⟨j.1 - 1, by omega⟩ Q)) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j.1 - 1, by omega⟩ : Fin m)),
              ← Finset.add_sum_erase _ _
                (Finset.mem_erase.mpr ⟨hne_idx.symm, Finset.mem_univ lastIdx⟩)]
            have hrest : ∑ l ∈ (Finset.univ.erase (⟨j.1 - 1, by omega⟩ : Fin m)).erase lastIdx,
                eval y.1 (pderiv l Q) * v_r l = 0 := by
              refine Finset.sum_eq_zero fun l hl ↦ ?_
              have hl1 : l ≠ lastIdx := (Finset.mem_erase.mp hl).1
              have hl2 : l ≠ ⟨j.1 - 1, by omega⟩ :=
                (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              simp [v_r, hl1, hl2]
            rw [hrest, add_zero]
            simp [v_r, hne_idx.symm]
          rw [hsum_pair]
          ring
        obtain ⟨w_tan, hw_tan⟩ : v_r ∈ (mfderiv I 𝓘(ℝ, Fin m → ℝ)
            (Subtype.val : MQ → Fin m → ℝ) y).range :=
          (TauCeti.range_mfderiv_coe_affineZeroLocus hpQ y).symm ▸ hv_ker
        have hmf0 := TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero.mp hy
        let prLast : (Fin m → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) lastIdx
        have hcomp : mvfderiv I hQ_fn y = prLast.comp (mvfderiv I Subtype.val y) :=
          (prLast.hasFDerivAt.hasMFDerivAt.comp y
            ((hval_c2 y).mdifferentiableAt two_ne_zero).hasMFDerivAt).mfderiv
        have h1 : mvfderiv I hQ_fn y w_tan = 0 :=
          congrArg (fun T ↦ NormedSpace.fromTangentSpace (hQ_fn y) (T w_tan)) hmf0
        rw [hcomp, ContinuousLinearMap.comp_apply] at h1
        change prLast (mvfderiv I Subtype.val y w_tan) = 0 at h1
        have h2 : mvfderiv I Subtype.val y w_tan = v_r := hw_tan
        rw [h2] at h1
        simp only [prLast, ContinuousLinearMap.proj_apply] at h1
        have hne_idx : (⟨j.1 - 1, by omega⟩ : Fin m) ≠ lastIdx := by
          intro hEq
          have := congrArg Fin.val hEq
          simp only [lastIdx] at this
          omega
        simp only [v_r, ite_eq_right_iff.mpr fun h ↦ absurd h hne_idx.symm, ↓reduceIte] at h1
        exact neg_eq_zero.mp h1
    exact ⟨y_min, y_max, hmin_cc, hmax_cc, hne, hcrit_in_G y_min hmin_crit,
      hcrit_in_G y_max hmax_crit⟩
  choose y_min y_max hy_min_cc hy_max_cc hy_ne hy_min_G hy_max_G using hex_minmax
  let ψ_G : ConnectedComponents MQ ⊕ ConnectedComponents MQ → TauCeti.affineZeroLocus G :=
    Sum.elim (fun C ↦ ⟨(y_min C).1, hy_min_G C⟩) (fun C ↦ ⟨(y_max C).1, hy_max_G C⟩)
  have hψG_inj : Function.Injective ψ_G := by
    intro u v hEq
    have hval : (ψ_G u).1 = (ψ_G v).1 := congrArg Subtype.val hEq
    rcases u with C₁ | C₁ <;> rcases v with C₂ | C₂
    · have hy : y_min C₁ = y_min C₂ := Subtype.ext hval
      congr 1
      rw [← hy_min_cc C₁, ← hy_min_cc C₂, hy]
    · exfalso
      have hy : y_min C₁ = y_max C₂ := Subtype.ext hval
      have hC : C₁ = C₂ := by
        rw [← hy_min_cc C₁, ← hy_max_cc C₂, hy]
      subst hC
      exact hy_ne C₁ hy
    · exfalso
      have hy : y_max C₁ = y_min C₂ := Subtype.ext hval
      have hC : C₁ = C₂ := by
        rw [← hy_max_cc C₁, ← hy_min_cc C₂, hy]
      subst hC
      exact hy_ne C₁ hy.symm
    · have hy : y_max C₁ = y_max C₂ := Subtype.ext hval
      congr 1
      rw [← hy_max_cc C₁, ← hy_max_cc C₂, hy]
  have hfin_cc1 : ∀ r : MvPolynomial (Fin m) ℝ,
      Finite (ConnectedComponents (TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ r))) := by
    intro r
    have hEq : TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ r) =
        {x : Fin m → ℝ | eval x r = 0} := by
      ext x; simp [TauCeti.mem_affineZeroLocus]
    have hsa : TauCeti.IsSemialgebraic (TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ r)) := by
      rw [hEq]; exact TauCeti.isSemialgebraic_eval_eq_zero r
    let j : ConnectedComponents (TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ r)) →
        Set (Fin m → ℝ) := fun C ↦
      connectedComponentIn (TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ r)) (Quotient.out C).val
    have hj : Function.Injective j := by
      intro C D hCD
      have h := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (Quotient.out C).property (Quotient.out D).property).2 hCD
      exact (Quotient.out_eq' C).symm.trans (h.trans (Quotient.out_eq' D))
    exact (Set.finite_range_iff hj).mp <| hsa.finite_image_connectedComponentIn.subset <| by
      rintro _ ⟨C, rfl⟩; exact ⟨(Quotient.out C).val, (Quotient.out C).property, rfl⟩
  have _ : Finite (ConnectedComponents M) := hfin_cc1 P
  have _ : Finite (ConnectedComponents MQ) := hfin_cc1 Q
  let eCC_MQ : ConnectedComponents MQ ≃ ConnectedComponents M :=
    { toFun := Quotient.map' eMQ fun a b h ↦
        connectedComponent_eq
          ((isConnected_connectedComponent.image eMQ
            eMQ.continuous.continuousOn).subset_connectedComponent
            ⟨a, mem_connectedComponent, rfl⟩ ⟨b, h ▸ mem_connectedComponent, rfl⟩)
      invFun := Quotient.map' eMQ.symm fun a b h ↦
        connectedComponent_eq
          ((isConnected_connectedComponent.image eMQ.symm
            eMQ.symm.continuous.continuousOn).subset_connectedComponent
            ⟨a, mem_connectedComponent, rfl⟩ ⟨b, h ▸ mem_connectedComponent, rfl⟩)
      left_inv := fun C ↦ Quotient.inductionOn' C fun x ↦
        congrArg ConnectedComponents.mk (eMQ.symm_apply_apply x)
      right_inv := fun C ↦ Quotient.inductionOn' C fun y ↦
        congrArg ConnectedComponents.mk (eMQ.apply_symm_apply y) }
  have hcard_M_MQ : Nat.card (ConnectedComponents M) = Nat.card (ConnectedComponents MQ) :=
    (Nat.card_congr eCC_MQ).symm
  have hcard_sum : 2 * Nat.card (ConnectedComponents MQ) ≤
      2 * (k * (2 * k - 1) ^ (m - 1)) := by
    calc 2 * Nat.card (ConnectedComponents MQ)
        = Nat.card (ConnectedComponents MQ ⊕ ConnectedComponents MQ) := by
            rw [Nat.card_sum, two_mul]
      _ ≤ Nat.card (TauCeti.affineZeroLocus G) := Nat.card_le_card_of_injective ψ_G hψG_inj
      _ ≤ 2 * (k * (2 * k - 1) ^ (m - 1)) := hbezout
  rw [hcard_M_MQ]
  omega

end SmoothHypersurface

end MvPolynomial
