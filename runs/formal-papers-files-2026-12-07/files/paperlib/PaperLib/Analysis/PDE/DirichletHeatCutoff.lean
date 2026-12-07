module

public import PaperLib.Analysis.PDE.DirichletInhomogeneousHeat
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.Multiplication
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spatial Cutoff Localization and Sobolev Integration by Parts for Dirichlet Heat Evolutions

Smooth cutoff operators on `TauCeti.W1p0`, restriction of localized `W_0^{1,2}(\Omega)` functions
onto intersections $\Omega \cap B$, weak integration by parts against $C^2$ weights on
$W_0^{1,2}(\Omega)$, operator-norm time differentiation of weighted $L^2(\Omega)$ multipliers, and
localized inhomogeneous Dirichlet heat evolutions $\partial_t(\psi u) - \Delta(\psi u) = \psi g -
2\langle\nabla\psi, \nabla u\rangle - (\Delta\psi) u$ under standard Lean axioms.

## Main declarations

* `MeasureTheory.w1p0ContDiffSMulL`: continuous linear multiplication by a bounded smooth cutoff
  on `TauCeti.W1p0 volume Ω p`.
* `MeasureTheory.w1p0CutoffRestrictL`: continuous linear cutoff-and-restriction operator
  `TauCeti.W1p0 volume Ω p →L[ℝ] TauCeti.W1p0 volume (Ω ⊓ B) p` when `tsupport ψ ⊆ B`.
* `MeasureTheory.integral_ibp_w1p0_bilin`, `MeasureTheory.integral_ibp_w1p0_sq`: Sobolev
  integration by parts on `TauCeti.W1p0 μ Ω 2` against `C²` functions with bounded gradient and
  Laplacian.
* `MeasureTheory.lpMulL`, `MeasureTheory.hasDerivAt_lpMulL`,
  `MeasureTheory.hasDerivAt_integral_inner_weight`: bounded `L²` weight multipliers and time
  differentiation of weighted `L²` inner products.
* `MeasureTheory.cutoffForcingLp`, `MeasureTheory.hasDerivAt_w1p0CutoffRestrictL_weak_pde`,
  `MeasureTheory.isWeakDirichletHeatEvolution_cutoff_of_hasDerivAt`: localized weak PDE and
  `IsWeakDirichletHeatEvolution` on `Ω ⊓ B`.
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Filter InnerProductSpace Laplacian Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Smooth multiplication and cutoff restriction on `W^{1,p}_0` -/

section CutoffOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Continuous linear multiplication by a smooth function `ψ` (with `|ψ| ≤ M` and `‖∇ψ‖ ≤ M`
on `Ω`) preserving `TauCeti.W1p0 volume Ω p`. -/
def w1p0ContDiffSMulL (Ω : Opens E) (p : ENNReal) [Fact (1 ≤ p)] (ψ : E → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) :
    TauCeti.W1p0 volume Ω p →L[ℝ] TauCeti.W1p0 volume Ω p :=
  (TauCeti.W1p.contDiffSMulL ψ hψ hM hψM hgradM).restrict fun u hu ↦ by
    rw [TauCeti.W1p.contDiffSMulL_apply]
    exact TauCeti.W1p.contDiffSMul_mem_w1p0Submodule hψ hM hψM hgradM hu

/-- Coercion of `w1p0ContDiffSMulL` to `W^{1,p}(\Omega)`. -/
@[simp]
theorem coe_w1p0ContDiffSMulL (Ω : Opens E) (p : ENNReal) [Fact (1 ≤ p)] (ψ : E → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : TauCeti.W1p0 volume Ω p) :
    (w1p0ContDiffSMulL Ω p ψ hψ hM hψM hgradM u : TauCeti.W1p volume Ω p) =
      TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM (u : TauCeti.W1p volume Ω p) := by
  rw [w1p0ContDiffSMulL, ContinuousLinearMap.coe_restrict_apply, TauCeti.W1p.contDiffSMulL_apply]

/-- Almost-everywhere value of `w1p0ContDiffSMulL`. -/
theorem value_w1p0ContDiffSMulL_ae (Ω : Opens E) (p : ENNReal) [Fact (1 ≤ p)] (ψ : E → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : TauCeti.W1p0 volume Ω p) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      TauCeti.W1p.value (w1p0ContDiffSMulL Ω p ψ hψ hM hψM hgradM u :
        TauCeti.W1p volume Ω p) x =
        ψ x * TauCeti.W1p.value (u : TauCeti.W1p volume Ω p) x := by
  simpa only [coe_w1p0ContDiffSMulL, smul_eq_mul] using
    TauCeti.W1p.value_contDiffSMul_ae hψ hM hψM hgradM (u : TauCeti.W1p volume Ω p)

/-- Almost-everywhere weak gradient of `w1p0ContDiffSMulL`. -/
theorem gradient_w1p0ContDiffSMulL_ae (Ω : Opens E) (p : ENNReal) [Fact (1 ≤ p)] (ψ : E → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : TauCeti.W1p0 volume Ω p) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      TauCeti.W1p.gradient (w1p0ContDiffSMulL Ω p ψ hψ hM hψM hgradM u :
        TauCeti.W1p volume Ω p) x =
        ψ x • TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω p) x +
          TauCeti.W1p.value (u : TauCeti.W1p volume Ω p) x • ∇ ψ x := by
  simpa only [coe_w1p0ContDiffSMulL] using
    TauCeti.W1p.gradient_contDiffSMul_ae hψ hM hψM hgradM (u : TauCeti.W1p volume Ω p)

/-- Weighted `L²` gradient Leibniz bound for `w1p0ContDiffSMulL` at `p = 2`. -/
theorem norm_gradient_w1p0ContDiffSMulL_sq_le (Ω : Opens E) (ψ : E → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : TauCeti.W1p0 volume Ω 2) :
    ‖TauCeti.W1p.gradient (w1p0ContDiffSMulL Ω 2 ψ hψ hM hψM hgradM u :
        TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      2 * (∫ x in (Ω : Set E),
        ψ x ^ 2 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2) +
      2 * (∫ x in (Ω : Set E),
        ‖∇ ψ x‖ ^ 2 * TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x ^ 2) := by
  simpa only [coe_w1p0ContDiffSMulL] using
    TauCeti.W1p.norm_gradient_contDiffSMul_sq_le hψ hM hψM hgradM (u : TauCeti.W1p volume Ω 2)

private lemma restrictL_contDiffSMul_mem_w1p0Submodule_inter {Ω B : Opens E} {p : ENNReal}
    [Fact (1 ≤ p)] {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hts : tsupport ψ ⊆ (B : Set E)) {u : TauCeti.W1p volume Ω p}
    (hu : u ∈ TauCeti.w1p0Submodule volume Ω p) :
    TauCeti.W1p.restrictL (inf_le_left : Ω ⊓ B ≤ Ω)
        (TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM u) ∈
      TauCeti.w1p0Submodule volume (Ω ⊓ B) p := by
  let L : TauCeti.W1p volume Ω p →L[ℝ] TauCeti.W1p volume (Ω ⊓ B) p :=
    (TauCeti.W1p.restrictL (inf_le_left : Ω ⊓ B ≤ Ω)).comp
      (TauCeti.W1p.contDiffSMulL ψ hψ hM hψM hgradM)
  have hclosed : IsClosed (L ⁻¹'
      (TauCeti.w1p0Submodule volume (Ω ⊓ B) p : Set (TauCeti.W1p volume (Ω ⊓ B) p))) :=
    (TauCeti.w1p0Submodule volume (Ω ⊓ B) p).isClosed.preimage L.continuous
  have htest : ∀ φ : 𝓓(Ω, ℝ), TauCeti.W1p.ofTestFunctionₗ volume Ω p φ ∈
      L ⁻¹' (TauCeti.w1p0Submodule volume (Ω ⊓ B) p : Set (TauCeti.W1p volume (Ω ⊓ B) p)) := by
    intro φ
    let Φ : 𝓓(Ω, ℝ) := ⟨ψ * (φ : E → ℝ), hψ.mul φ.contDiff,
      φ.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans φ.tsupport_subset⟩
    let Ψ : 𝓓(Ω ⊓ B, ℝ) := ⟨ψ * (φ : E → ℝ), hψ.mul φ.contDiff,
      φ.hasCompactSupport.mul_left,
      subset_inter (tsupport_mul_subset_right.trans φ.tsupport_subset)
        (tsupport_mul_subset_left.trans hts)⟩
    have hΦ : (Φ : E → ℝ) = ψ * (φ : E → ℝ) := TestFunction.coe_mk
    have hΨ : (Ψ : E → ℝ) = ψ * (φ : E → ℝ) := TestFunction.coe_mk
    have hres : TauCeti.W1p.restrictL (inf_le_left : Ω ⊓ B ≤ Ω)
          (TauCeti.W1p.ofTestFunctionₗ volume Ω p Φ) =
        TauCeti.W1p.ofTestFunctionₗ volume (Ω ⊓ B) p Ψ := by
      refine TauCeti.W1p.ext_value (Lp.ext ?_)
      have hmono : ae (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) ≤
          ae (volume.restrict (Ω : Set E)) :=
        ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr inf_le_left) le_rfl)
      filter_upwards [TauCeti.W1p.value_restrictL_ae (inf_le_left : Ω ⊓ B ≤ Ω)
          (TauCeti.W1p.ofTestFunctionₗ volume Ω p Φ),
        (TauCeti.testFunctionLp_apply_ae (mu := volume) p Φ).filter_mono hmono,
        TauCeti.testFunctionLp_apply_ae (mu := volume) p Ψ] with x h1 h2 h3
      rw [h1, TauCeti.W1p.value_ofTestFunctionₗ, h2, TauCeti.W1p.value_ofTestFunctionₗ, h3,
        hΦ, hΨ]
    rw [mem_preimage, SetLike.mem_coe, ContinuousLinearMap.comp_apply,
      TauCeti.W1p.contDiffSMulL_apply,
      TauCeti.W1p.contDiffSMul_ofTestFunctionₗ hψ hM hψM hgradM φ Φ hΦ, hres]
    exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule Ψ
  simpa only [L, mem_preimage, SetLike.mem_coe, ContinuousLinearMap.comp_apply,
    TauCeti.W1p.contDiffSMulL_apply] using TauCeti.w1p0Submodule_subset_of_isClosed hclosed htest hu

/-- Continuous linear cutoff-and-restriction map `TauCeti.W1p0 volume Ω p →L[ℝ]`
`TauCeti.W1p0 volume (Ω ⊓ B) p` for a smooth function `ψ` bounded with bounded gradient on `Ω`
and `tsupport ψ ⊆ B`. -/
def w1p0CutoffRestrictL {Ω B : Opens E} (p : ENNReal) [Fact (1 ≤ p)] {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hts : tsupport ψ ⊆ (B : Set E)) :
    TauCeti.W1p0 volume Ω p →L[ℝ] TauCeti.W1p0 volume (Ω ⊓ B) p :=
  ((TauCeti.W1p.restrictL (inf_le_left : Ω ⊓ B ≤ Ω)).comp
      (TauCeti.W1p.contDiffSMulL ψ hψ hM hψM hgradM)).restrict fun u hu ↦ by
    rw [ContinuousLinearMap.comp_apply, TauCeti.W1p.contDiffSMulL_apply]
    exact restrictL_contDiffSMul_mem_w1p0Submodule_inter hψ hM hψM hgradM hts hu

/-- Coercion of `w1p0CutoffRestrictL` to `W^{1,p}(Ω ⊓ B)`. -/
theorem coe_w1p0CutoffRestrictL {Ω B : Opens E} (p : ENNReal) [Fact (1 ≤ p)] {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hts : tsupport ψ ⊆ (B : Set E))
    (u : TauCeti.W1p0 volume Ω p) :
    (w1p0CutoffRestrictL p hψ hM hψM hgradM hts u : TauCeti.W1p volume (Ω ⊓ B) p) =
      TauCeti.W1p.restrictL (inf_le_left : Ω ⊓ B ≤ Ω)
        (TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM (u : TauCeti.W1p volume Ω p)) := by
  rw [w1p0CutoffRestrictL, ContinuousLinearMap.coe_restrict_apply,
    ContinuousLinearMap.comp_apply, TauCeti.W1p.contDiffSMulL_apply]

/-- Almost-everywhere value of `w1p0CutoffRestrictL` on `Ω ⊓ B`. -/
theorem value_w1p0CutoffRestrictL_ae {Ω B : Opens E} (p : ENNReal) [Fact (1 ≤ p)] {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hts : tsupport ψ ⊆ (B : Set E))
    (u : TauCeti.W1p0 volume Ω p) :
    ∀ᵐ x ∂volume.restrict ((Ω ⊓ B : Opens E) : Set E),
      TauCeti.W1p.value (w1p0CutoffRestrictL p hψ hM hψM hgradM hts u :
        TauCeti.W1p volume (Ω ⊓ B) p) x =
        ψ x * TauCeti.W1p.value (u : TauCeti.W1p volume Ω p) x := by
  have hmono : ae (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) ≤
      ae (volume.restrict (Ω : Set E)) :=
    ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr inf_le_left) le_rfl)
  filter_upwards [TauCeti.W1p.value_restrictL_ae (inf_le_left : Ω ⊓ B ≤ Ω)
      (TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM (u : TauCeti.W1p volume Ω p)),
    (TauCeti.W1p.value_contDiffSMul_ae hψ hM hψM hgradM
      (u : TauCeti.W1p volume Ω p)).filter_mono hmono] with x h1 h2
  rw [coe_w1p0CutoffRestrictL, h1, h2, smul_eq_mul]

/-- Almost-everywhere weak gradient of `w1p0CutoffRestrictL` on `Ω ⊓ B`. -/
theorem gradient_w1p0CutoffRestrictL_ae {Ω B : Opens E} (p : ENNReal) [Fact (1 ≤ p)]
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hts : tsupport ψ ⊆ (B : Set E))
    (u : TauCeti.W1p0 volume Ω p) :
    ∀ᵐ x ∂volume.restrict ((Ω ⊓ B : Opens E) : Set E),
      TauCeti.W1p.gradient (w1p0CutoffRestrictL p hψ hM hψM hgradM hts u :
        TauCeti.W1p volume (Ω ⊓ B) p) x =
        ψ x • TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω p) x +
          TauCeti.W1p.value (u : TauCeti.W1p volume Ω p) x • ∇ ψ x := by
  have hmono : ae (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) ≤
      ae (volume.restrict (Ω : Set E)) :=
    ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr inf_le_left) le_rfl)
  filter_upwards [TauCeti.W1p.gradient_restrictL_ae (inf_le_left : Ω ⊓ B ≤ Ω)
      (TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM (u : TauCeti.W1p volume Ω p)),
    (TauCeti.W1p.gradient_contDiffSMul_ae hψ hM hψM hgradM
      (u : TauCeti.W1p volume Ω p)).filter_mono hmono] with x h1 h2
  rw [coe_w1p0CutoffRestrictL, h1, h2]

/-- Extending `w1p0CutoffRestrictL u` by zero from `Ω ⊓ B` back to `Ω` recovers
`w1p0ContDiffSMulL ψ u`. -/
theorem extendByZeroL_w1p0CutoffRestrictL {Ω B : Opens E} (p : ENNReal) [Fact (1 ≤ p)]
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hts : tsupport ψ ⊆ (B : Set E))
    (u : TauCeti.W1p0 volume Ω p) :
    TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ B ≤ Ω)
        (w1p0CutoffRestrictL p hψ hM hψM hgradM hts u) =
      w1p0ContDiffSMulL Ω p ψ hψ hM hψM hgradM u := by
  apply Subtype.ext; apply TauCeti.W1p.ext_value; apply Lp.ext
  have hmeas : MeasurableSet ((Ω ⊓ B : Opens E) : Set E) := (Ω ⊓ B).isOpen.measurableSet
  have hsub : ((Ω ⊓ B : Opens E) : Set E) ⊆ (Ω : Set E) := SetLike.coe_subset_coe.mpr inf_le_left
  have hval_res :
      ∀ᵐ x ∂(volume.restrict (Ω : Set E)).restrict ((Ω ⊓ B : Opens E) : Set E),
        TauCeti.W1p.value (w1p0CutoffRestrictL p hψ hM hψM hgradM hts u :
          TauCeti.W1p volume (Ω ⊓ B) p) x =
          ψ x * TauCeti.W1p.value (u : TauCeti.W1p volume Ω p) x := by
    rw [Measure.restrict_restrict hmeas, inter_eq_left.mpr hsub]
    exact value_w1p0CutoffRestrictL_ae p hψ hM hψM hgradM hts u
  rw [TauCeti.W1p0.value_extendByZeroL]
  filter_upwards [TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hmeas.nullMeasurableSet hsub
      (TauCeti.W1p.value (w1p0CutoffRestrictL p hψ hM hψM hgradM hts u :
        TauCeti.W1p volume (Ω ⊓ B) p)),
    value_w1p0ContDiffSMulL_ae Ω p ψ hψ hM hψM hgradM u,
    (ae_restrict_iff' hmeas).1 hval_res,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hx3 hxO
  rw [hx1, hx2]
  by_cases hxB : x ∈ (B : Set E)
  · have hxOB : x ∈ ((Ω ⊓ B : Opens E) : Set E) := ⟨hxO, hxB⟩
    rw [indicator_of_mem hxOB, hx3 hxOB]
  · have hxOB : x ∉ ((Ω ⊓ B : Opens E) : Set E) := fun hx ↦ hxB hx.2
    rw [indicator_of_notMem hxOB, image_eq_zero_of_notMem_tsupport
      (fun h ↦ hxB (hts h)), zero_mul]

end CutoffOperators

/-! ### Bounded `L²` multipliers and Sobolev integration by parts -/

section LpMulAndIBP

section LpMul

variable {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma memLp_lpMul {μ : Measure E} (Ω : Opens E) (φ : E → ℝ)
    (hφm : AEStronglyMeasurable φ (μ.restrict (Ω : Set E))) {M : ℝ} (hM : 0 ≤ M)
    (hφM : ∀ x ∈ (Ω : Set E), |φ x| ≤ M) (f : Lp F 2 (μ.restrict (Ω : Set E))) :
    MemLp (fun x ↦ φ x • f x) 2 (μ.restrict (Ω : Set E)) := by
  refine MemLp.of_le ((Lp.memLp f).const_smul M) (hφm.smul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (hφM x hx) (norm_nonneg _)

/-- Bounded continuous linear multiplication on `Lp F 2 (μ.restrict Ω)` by a scalar function
`φ : E → ℝ` with `|φ x| ≤ M` on `Ω`. -/
def lpMulL {μ : Measure E} (Ω : Opens E) (φ : E → ℝ)
    (hφm : AEStronglyMeasurable φ (μ.restrict (Ω : Set E))) {M : ℝ} (hM : 0 ≤ M)
    (hφM : ∀ x ∈ (Ω : Set E), |φ x| ≤ M) :
    Lp F 2 (μ.restrict (Ω : Set E)) →L[ℝ] Lp F 2 (μ.restrict (Ω : Set E)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_lpMul Ω φ hφm hM hφM f).toLp _
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp (memLp_lpMul Ω φ hφm hM hφM (f + g)),
          MemLp.coeFn_toLp (memLp_lpMul Ω φ hφm hM hφM f),
          MemLp.coeFn_toLp (memLp_lpMul Ω φ hφm hM hφM g),
          Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_lpMul Ω φ hφm hM hφM f).toLp _)
            ((memLp_lpMul Ω φ hφm hM hφM g).toLp _)] with x hfg hf hg ha1 ha2
        rw [ha2, Pi.add_apply, hfg, hf, hg, ha1, Pi.add_apply, smul_add])
      map_smul' := fun c f ↦ Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp (memLp_lpMul Ω φ hφm hM hφM (c • f)),
          MemLp.coeFn_toLp (memLp_lpMul Ω φ hφm hM hφM f),
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_lpMul Ω φ hφm hM hφM f).toLp _)] with x hcf hf hs1 hs2
        rw [RingHom.id_apply, hs2, Pi.smul_apply, hcf, hf, hs1, Pi.smul_apply, smul_comm]) }
    M fun f ↦ by
      have hle : ‖(memLp_lpMul Ω φ hφm hM hφM f).toLp _‖ ≤ ‖M • f‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_lpMul Ω φ hφm hM hφM f), Lp.coeFn_smul M f,
          ae_restrict_mem Ω.isOpen.measurableSet] with x hx hsmul hxO
        rw [hx, hsmul, Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hφM x hxO) (norm_nonneg _)
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hM] using hle

/-- Almost-everywhere evaluation of `lpMulL`. -/
theorem coeFn_lpMulL_ae {μ : Measure E} (Ω : Opens E) (φ : E → ℝ)
    (hφm : AEStronglyMeasurable φ (μ.restrict (Ω : Set E))) {M : ℝ} (hM : 0 ≤ M)
    (hφM : ∀ x ∈ (Ω : Set E), |φ x| ≤ M) (f : Lp F 2 (μ.restrict (Ω : Set E))) :
    lpMulL (F := F) Ω φ hφm hM hφM f =ᵐ[μ.restrict (Ω : Set E)] fun x ↦ φ x • f x :=
  (memLp_lpMul Ω φ hφm hM hφM f).coeFn_toLp

/-- Operator norm bound for `lpMulL`. -/
theorem norm_lpMulL_le {μ : Measure E} (Ω : Opens E) (φ : E → ℝ)
    (hφm : AEStronglyMeasurable φ (μ.restrict (Ω : Set E))) {M : ℝ} (hM : 0 ≤ M)
    (hφM : ∀ x ∈ (Ω : Set E), |φ x| ≤ M) :
    ‖lpMulL (F := F) Ω φ hφm hM hφM‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM _

private lemma lpMulL_sub_eq_norm_le {μ : Measure E} (Ω : Opens E) {φ₁ φ₂ : E → ℝ}
    (h₁m : AEStronglyMeasurable φ₁ (μ.restrict (Ω : Set E)))
    (h₂m : AEStronglyMeasurable φ₂ (μ.restrict (Ω : Set E)))
    {M₁ M₂ D : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hD : 0 ≤ D)
    (h₁M : ∀ x ∈ (Ω : Set E), |φ₁ x| ≤ M₁) (h₂M : ∀ x ∈ (Ω : Set E), |φ₂ x| ≤ M₂)
    (hdiff : ∀ x ∈ (Ω : Set E), |φ₁ x - φ₂ x| ≤ D) :
    ‖lpMulL (F := F) Ω φ₁ h₁m hM₁ h₁M - lpMulL (F := F) Ω φ₂ h₂m hM₂ h₂M‖ ≤ D := by
  refine ContinuousLinearMap.opNorm_le_bound _ hD fun f ↦ ?_
  have hle : ‖lpMulL (F := F) Ω φ₁ h₁m hM₁ h₁M f - lpMulL (F := F) Ω φ₂ h₂m hM₂ h₂M f‖ ≤
      ‖D • f‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (lpMulL (F := F) Ω φ₁ h₁m hM₁ h₁M f)
        (lpMulL (F := F) Ω φ₂ h₂m hM₂ h₂M f),
      coeFn_lpMulL_ae Ω φ₁ h₁m hM₁ h₁M f, coeFn_lpMulL_ae Ω φ₂ h₂m hM₂ h₂M f,
      Lp.coeFn_smul D f, ae_restrict_mem Ω.isOpen.measurableSet] with x hs h1 h2 hsmul hxO
    rw [hs, Pi.sub_apply, h1, h2, ← sub_smul, hsmul, Pi.smul_apply, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hD]
    exact mul_le_mul_of_nonneg_right (hdiff x hxO) (norm_nonneg _)
  simpa only [FunLike.coe_sub, Pi.sub_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hD] using hle

/-- Operator-norm differentiability of a time-dependent weight multiplier `t ↦ lpMulL Ω (w t)`
from a uniform quadratic Taylor bound on `Ω`. -/
theorem hasDerivAt_lpMulL {μ : Measure E} (Ω : Opens E)
    (w : ℝ → E → ℝ) (w' : E → ℝ) {t₀ : ℝ}
    (hwm : ∀ t, AEStronglyMeasurable (w t) (μ.restrict (Ω : Set E)))
    (hw'm : AEStronglyMeasurable w' (μ.restrict (Ω : Set E)))
    (M : ℝ → ℝ) (hM : ∀ t, 0 ≤ M t) (hwM : ∀ t, ∀ x ∈ (Ω : Set E), |w t x| ≤ M t)
    {M' : ℝ} (hM' : 0 ≤ M') (hw'M : ∀ x ∈ (Ω : Set E), |w' x| ≤ M')
    {C : ℝ} (hC : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ (Ω : Set E),
      |w t x - w t₀ x - (t - t₀) * w' x| ≤ C * (t - t₀) ^ 2) :
    HasDerivAt (fun t ↦ lpMulL (F := F) Ω (w t) (hwm t) (hM t) (hwM t))
      (lpMulL (F := F) Ω w' hw'm hM' hw'M) t₀ := by
  rw [hasDerivAt_iff_isLittleO]
  have hbd : ∀ᶠ t in 𝓝 t₀,
      ‖lpMulL (F := F) Ω (w t) (hwm t) (hM t) (hwM t) -
        lpMulL (F := F) Ω (w t₀) (hwm t₀) (hM t₀) (hwM t₀) -
        (t - t₀) • lpMulL (F := F) Ω w' hw'm hM' hw'M‖ ≤
        max C 0 * ‖t - t₀‖ ^ 2 := by
    refine hC.mono fun t ht ↦ ?_
    have hD : 0 ≤ max C 0 * (t - t₀) ^ 2 := mul_nonneg (le_max_right C 0) (sq_nonneg _)
    have hdiff : ∀ x ∈ (Ω : Set E), |w t x - w t₀ x - (t - t₀) * w' x| ≤
        max C 0 * (t - t₀) ^ 2 := fun x hx ↦
      (ht x hx).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
    refine ContinuousLinearMap.opNorm_le_bound _ (by simpa only [Real.norm_eq_abs, sq_abs] using hD)
      fun f ↦ ?_
    have hle : ‖(lpMulL (F := F) Ω (w t) (hwm t) (hM t) (hwM t) -
        lpMulL (F := F) Ω (w t₀) (hwm t₀) (hM t₀) (hwM t₀) -
        (t - t₀) • lpMulL (F := F) Ω w' hw'm hM' hw'M) f‖ ≤
        ‖(max C 0 * (t - t₀) ^ 2) • f‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [
        Lp.coeFn_sub
          ((lpMulL (F := F) Ω (w t) (hwm t) (hM t) (hwM t) -
            lpMulL (F := F) Ω (w t₀) (hwm t₀) (hM t₀) (hwM t₀)) f)
          (((t - t₀) • lpMulL (F := F) Ω w' hw'm hM' hw'M) f),
        Lp.coeFn_sub
          (lpMulL (F := F) Ω (w t) (hwm t) (hM t) (hwM t) f)
          (lpMulL (F := F) Ω (w t₀) (hwm t₀) (hM t₀) (hwM t₀) f),
        Lp.coeFn_smul (t - t₀) (lpMulL (F := F) Ω w' hw'm hM' hw'M f),
        coeFn_lpMulL_ae (F := F) Ω (w t) (hwm t) (hM t) (hwM t) f,
        coeFn_lpMulL_ae (F := F) Ω (w t₀) (hwm t₀) (hM t₀) (hwM t₀) f,
        coeFn_lpMulL_ae (F := F) Ω w' hw'm hM' hw'M f,
        Lp.coeFn_smul (max C 0 * (t - t₀) ^ 2) f,
        ae_restrict_mem Ω.isOpen.measurableSet]
        with x hs1 hs2 hs3 hw1 hw2 hw' hsmul hxO
      have hsub1 : (lpMulL (F := F) Ω (w t) (hwm t) (hM t) (hwM t) f -
          lpMulL (F := F) Ω (w t₀) (hwm t₀) (hM t₀) (hwM t₀) f) x =
          (w t x - w t₀ x) • f x := by
        rw [hs2, Pi.sub_apply, hw1, hw2, sub_smul]
      change ‖((lpMulL (F := F) Ω (w t) (hwm t) (hM t) (hwM t) -
          lpMulL (F := F) Ω (w t₀) (hwm t₀) (hM t₀) (hwM t₀)) f -
          ((t - t₀) • lpMulL (F := F) Ω w' hw'm hM' hw'M) f) x‖ ≤ _
      rw [hs1, Pi.sub_apply, FunLike.coe_sub, Pi.sub_apply, hsub1,
        FunLike.coe_smul, Pi.smul_apply, hs3, Pi.smul_apply, hw', smul_smul,
        ← sub_smul, hsmul, Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hD]
      exact mul_le_mul_of_nonneg_right (hdiff x hxO) (norm_nonneg _)
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hD, sq_abs] using hle
  have ht0 : Tendsto (fun t ↦ max C 0 * ‖t - t₀‖) (𝓝 t₀) (𝓝 0) := by
    have ht0' : Tendsto (fun t ↦ max C 0 * ‖t - t₀‖) (𝓝 t₀) (𝓝 (max C 0 * ‖t₀ - t₀‖)) :=
      tendsto_const_nhds.mul (continuous_id.sub continuous_const).norm.continuousAt
    simpa only [sub_self, norm_zero, mul_zero] using ht0'
  exact Asymptotics.IsLittleO.of_bound fun c hc ↦
    ((ht0.eventually (Metric.ball_mem_nhds 0 hc)).and hbd).mono fun t ht ↦ by
      have h1 : |max C 0 * ‖t - t₀‖| ≤ c := by simpa [Real.dist_eq] using ht.1.le
      calc ‖lpMulL (F := F) Ω (w t) (hwm t) (hM t) (hwM t) -
            lpMulL (F := F) Ω (w t₀) (hwm t₀) (hM t₀) (hwM t₀) -
            (t - t₀) • lpMulL (F := F) Ω w' hw'm hM' hw'M‖
          ≤ max C 0 * ‖t - t₀‖ ^ 2 := ht.2
        _ = (max C 0 * ‖t - t₀‖) * ‖t - t₀‖ := by rw [sq, mul_assoc]
        _ ≤ c * ‖t - t₀‖ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h1) (norm_nonneg _)

end LpMul

section LpMulInner

variable {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Inner product representation for `lpMulL` when `F` is a real inner product space. -/
theorem inner_lpMulL_eq_integral {μ : Measure E} (Ω : Opens E) (φ : E → ℝ)
    (hφm : AEStronglyMeasurable φ (μ.restrict (Ω : Set E))) {M : ℝ} (hM : 0 ≤ M)
    (hφM : ∀ x ∈ (Ω : Set E), |φ x| ≤ M) (u v : Lp F 2 (μ.restrict (Ω : Set E))) :
    ⟪u, lpMulL Ω φ hφm hM hφM v⟫_ℝ = ∫ x in (Ω : Set E), φ x * ⟪u x, v x⟫_ℝ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpMulL_ae (F := F) Ω φ hφm hM hφM v] with x hx
  rw [hx, real_inner_smul_right]

/-- Time differentiation of the weighted `L²(Ω)` inner product
`t ↦ ∫ x in Ω, w t x * ‖g t x‖ ^ 2 ∂μ` when `g` has a time derivative in `L²(Ω; F)` and
`w` satisfies a uniform quadratic Taylor bound on `Ω`. -/
theorem hasDerivAt_integral_inner_weight {μ : Measure E} (Ω : Opens E)
    (g : ℝ → Lp F 2 (μ.restrict (Ω : Set E))) (g' : Lp F 2 (μ.restrict (Ω : Set E)))
    (w : ℝ → E → ℝ) (w' : E → ℝ) {t₀ : ℝ}
    (hg : HasDerivAt g g' t₀)
    (hwm : ∀ t, AEStronglyMeasurable (w t) (μ.restrict (Ω : Set E)))
    (hw'm : AEStronglyMeasurable w' (μ.restrict (Ω : Set E)))
    (M : ℝ → ℝ) (hM : ∀ t, 0 ≤ M t) (hwM : ∀ t, ∀ x ∈ (Ω : Set E), |w t x| ≤ M t)
    {M' : ℝ} (hM' : 0 ≤ M') (hw'M : ∀ x ∈ (Ω : Set E), |w' x| ≤ M')
    {C : ℝ} (hC : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ (Ω : Set E),
      |w t x - w t₀ x - (t - t₀) * w' x| ≤ C * (t - t₀) ^ 2) :
    HasDerivAt
      (fun t ↦ ∫ x in (Ω : Set E), w t x * ‖g t x‖ ^ 2 ∂μ)
      (2 * ∫ x in (Ω : Set E), w t₀ x * ⟪g' x, g t₀ x⟫_ℝ ∂μ +
        ∫ x in (Ω : Set E), w' x * ‖g t₀ x‖ ^ 2 ∂μ) t₀ := by
  let M_op : ℝ → Lp F 2 (μ.restrict (Ω : Set E)) →L[ℝ] Lp F 2 (μ.restrict (Ω : Set E)) :=
    fun t ↦ lpMulL Ω (w t) (hwm t) (hM t) (hwM t)
  let M'_op : Lp F 2 (μ.restrict (Ω : Set E)) →L[ℝ] Lp F 2 (μ.restrict (Ω : Set E)) :=
    lpMulL Ω w' hw'm hM' hw'M
  have hM_deriv : HasDerivAt M_op M'_op t₀ :=
    hasDerivAt_lpMulL Ω w w' hwm hw'm M hM hwM hM' hw'M hC
  have hMg : HasDerivAt (fun t ↦ M_op t (g t)) (M'_op (g t₀) + M_op t₀ g') t₀ := by
    simpa only [add_apply] using hM_deriv.clm_apply hg
  have hinner := hg.inner (𝕜 := ℝ) hMg
  have heq_fun : (fun t ↦ ⟪g t, M_op t (g t)⟫_ℝ) =
      fun t ↦ ∫ x in (Ω : Set E), w t x * ‖g t x‖ ^ 2 ∂μ := by
    ext t
    rw [inner_lpMulL_eq_integral]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq]
  have heq_val : ⟪g t₀, M'_op (g t₀) + M_op t₀ g'⟫_ℝ + ⟪g', M_op t₀ (g t₀)⟫_ℝ =
      2 * ∫ x in (Ω : Set E), w t₀ x * ⟪g' x, g t₀ x⟫_ℝ ∂μ +
        ∫ x in (Ω : Set E), w' x * ‖g t₀ x‖ ^ 2 ∂μ := by
    rw [inner_add_right, inner_lpMulL_eq_integral, inner_lpMulL_eq_integral,
      inner_lpMulL_eq_integral]
    have hsym : ∫ x in (Ω : Set E), w t₀ x * ⟪g t₀ x, g' x⟫_ℝ ∂μ =
        ∫ x in (Ω : Set E), w t₀ x * ⟪g' x, g t₀ x⟫_ℝ ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [real_inner_comm]
    have hnorm : ∫ x in (Ω : Set E), w' x * ⟪g t₀ x, g t₀ x⟫_ℝ ∂μ =
        ∫ x in (Ω : Set E), w' x * ‖g t₀ x‖ ^ 2 ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [real_inner_self_eq_norm_sq]
    rw [hsym, hnorm]; ring
  rwa [heq_fun, heq_val] at hinner

end LpMulInner

section SobolevIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_lpSmulVec {μ : Measure E} (Ω : Opens E) (vec : E → E)
    (hvm : AEStronglyMeasurable vec (μ.restrict (Ω : Set E))) {M : ℝ} (hM : 0 ≤ M)
    (hvM : ∀ x ∈ (Ω : Set E), ‖vec x‖ ≤ M) (f : Lp ℝ 2 (μ.restrict (Ω : Set E))) :
    MemLp (fun x ↦ f x • vec x) 2 (μ.restrict (Ω : Set E)) := by
  refine MemLp.of_le ((Lp.memLp f).const_mul M) ((Lp.aestronglyMeasurable f).smul hvm) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simp only [norm_smul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hM, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hvM x hx) (abs_nonneg _)

private def lpSmulVecL {μ : Measure E} (Ω : Opens E) (vec : E → E)
    (hvm : AEStronglyMeasurable vec (μ.restrict (Ω : Set E))) {M : ℝ} (hM : 0 ≤ M)
    (hvM : ∀ x ∈ (Ω : Set E), ‖vec x‖ ≤ M) :
    Lp ℝ 2 (μ.restrict (Ω : Set E)) →L[ℝ] Lp E 2 (μ.restrict (Ω : Set E)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_lpSmulVec Ω vec hvm hM hvM f).toLp _
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp (memLp_lpSmulVec Ω vec hvm hM hvM (f + g)),
          MemLp.coeFn_toLp (memLp_lpSmulVec Ω vec hvm hM hvM f),
          MemLp.coeFn_toLp (memLp_lpSmulVec Ω vec hvm hM hvM g),
          Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_lpSmulVec Ω vec hvm hM hvM f).toLp _)
            ((memLp_lpSmulVec Ω vec hvm hM hvM g).toLp _)] with x hfg hf hg ha1 ha2
        rw [ha2, Pi.add_apply, hfg, hf, hg, ha1, Pi.add_apply, add_smul])
      map_smul' := fun c f ↦ Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp (memLp_lpSmulVec Ω vec hvm hM hvM (c • f)),
          MemLp.coeFn_toLp (memLp_lpSmulVec Ω vec hvm hM hvM f),
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_lpSmulVec Ω vec hvm hM hvM f).toLp _)]
          with x hcf hf hs1 hs2
        rw [RingHom.id_apply, hs2, Pi.smul_apply, hcf, hf, hs1, Pi.smul_apply,
          smul_eq_mul, mul_smul]) }
    M fun f ↦ by
      have hle : ‖(memLp_lpSmulVec Ω vec hvm hM hvM f).toLp _‖ ≤ ‖M • f‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_lpSmulVec Ω vec hvm hM hvM f), Lp.coeFn_smul M f,
          ae_restrict_mem Ω.isOpen.measurableSet] with x hx hsmul hxO
        rw [hx, hsmul, Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hM, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hvM x hxO) (abs_nonneg _)
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hM] using hle

private lemma coeFn_lpSmulVecL_ae {μ : Measure E} (Ω : Opens E) (vec : E → E)
    (hvm : AEStronglyMeasurable vec (μ.restrict (Ω : Set E))) {M : ℝ} (hM : 0 ≤ M)
    (hvM : ∀ x ∈ (Ω : Set E), ‖vec x‖ ≤ M) (f : Lp ℝ 2 (μ.restrict (Ω : Set E))) :
    lpSmulVecL Ω vec hvm hM hvM f =ᵐ[μ.restrict (Ω : Set E)] fun x ↦ f x • vec x :=
  (memLp_lpSmulVec Ω vec hvm hM hvM f).coeFn_toLp

private lemma inner_gradient_lpSmulVecL_eq {μ : Measure E} [μ.IsAddHaarMeasure] (Ω : Opens E)
    (vec : E → E) (hvm : AEStronglyMeasurable vec (μ.restrict (Ω : Set E))) {M : ℝ} (hM : 0 ≤ M)
    (hvM : ∀ x ∈ (Ω : Set E), ‖vec x‖ ≤ M) (v w : TauCeti.W1p μ Ω 2) :
    ⟪TauCeti.W1p.gradient w,
      lpSmulVecL Ω vec hvm hM hvM (TauCeti.W1p.value v)⟫_ℝ =
      ∫ x in (Ω : Set E),
        TauCeti.W1p.value v x * ⟪TauCeti.W1p.gradient w x, vec x⟫_ℝ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpSmulVecL_ae Ω vec hvm hM hvM (TauCeti.W1p.value v)] with x hx
  rw [hx, real_inner_smul_right]

section FiniteDimIBP

variable [FiniteDimensional ℝ E]

private lemma testFunction_ibp_laplacian {μ : Measure E} [μ.IsAddHaarMeasure]
    (Ω : Opens E) (Φ : 𝓓(Ω, ℝ)) {η : E → ℝ} (hη : ContDiff ℝ 2 η) :
    ∫ x, ⟪∇ (Φ : E → ℝ) x, ∇ η x⟫_ℝ ∂μ = -∫ x, (Φ : E → ℝ) x * Δ η x ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  have hη1 : ContDiff ℝ 1 (fderiv ℝ η) := hη.fderiv_right (by norm_num)
  have hline : ∀ y v, lineDeriv ℝ (Φ : E → ℝ) y v = fderiv ℝ (Φ : E → ℝ) y v := fun y v ↦
    (Φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
  have hΔ : ∀ x, Δ η x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ η y (b i)) x (b i) := fun x ↦
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hη1.differentiable one_ne_zero x)
  have hgi : ∀ i, ContDiff ℝ 1 (fun y ↦ fderiv ℝ η y (b i)) := fun i ↦
    hη1.clm_apply contDiff_const
  have hdir : ∀ i, ∫ x, fderiv ℝ (Φ : E → ℝ) x (b i) * fderiv ℝ η x (b i) ∂μ =
      -∫ x, (Φ : E → ℝ) x * fderiv ℝ (fun y ↦ fderiv ℝ η y (b i)) x (b i) ∂μ := fun i ↦ by
    have hloc1 : LocallyIntegrableOn (fun y ↦ fderiv ℝ η y (b i)) Ω μ :=
      (hgi i).continuous.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
    have hloc2 : LocallyIntegrableOn (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ η z (b i)) y (b i))
        Ω μ :=
      ContinuousOn.locallyIntegrableOn
        (((hgi i).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
        Ω.isOpen.measurableSet
    have hw : TauCeti.HasWeakLineDerivOn μ Ω (fun y ↦ fderiv ℝ η y (b i))
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ η z (b i)) y (b i)) (b i) :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hloc1 hloc2 fun x _ ↦
        (((hgi i).differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (b i))
    have e := hw.integral_lineDeriv_smul_eq_neg_integral_smul Φ
    simpa only [hline, smul_eq_mul] using e
  have hint1 : ∀ i, Integrable (fun x ↦ fderiv ℝ (Φ : E → ℝ) x (b i) * fderiv ℝ η x (b i)) μ :=
    fun i ↦ by
      have h := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        ((hgi i).continuous.continuousOn.locallyIntegrableOn (μ := μ) Ω.isOpen.measurableSet)
        Φ (b i)
      simpa only [hline, smul_eq_mul] using h
  have hint2 : ∀ i,
      Integrable (fun x ↦ (Φ : E → ℝ) x * fderiv ℝ (fun y ↦ fderiv ℝ η y (b i)) x (b i)) μ :=
    fun i ↦ Φ.integrable_smul
      (ContinuousOn.locallyIntegrableOn
        (((hgi i).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
        (μ := μ) Ω.isOpen.measurableSet)
  calc ∫ x, ⟪∇ (Φ : E → ℝ) x, ∇ η x⟫_ℝ ∂μ
      = ∫ x, ∑ i, fderiv ℝ (Φ : E → ℝ) x (b i) * fderiv ℝ η x (b i) ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [← b.sum_inner_mul_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [← toDual_gradient, toDual_apply_apply, real_inner_comm]
    _ = ∑ i, ∫ x, fderiv ℝ (Φ : E → ℝ) x (b i) * fderiv ℝ η x (b i) ∂μ :=
        integral_finsetSum _ fun i _ ↦ hint1 i
    _ = -∑ i, ∫ x, (Φ : E → ℝ) x * fderiv ℝ (fun y ↦ fderiv ℝ η y (b i)) x (b i) ∂μ := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hdir i
    _ = -∫ x, (Φ : E → ℝ) x * Δ η x ∂μ := by
        rw [← integral_finsetSum _ fun i _ ↦ hint2 i]
        congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only; rw [hΔ x, Finset.mul_sum]

private lemma testFunction_ibp_bilin {μ : Measure E} [μ.IsAddHaarMeasure]
    (Ω : Opens E) (φ χ : 𝓓(Ω, ℝ)) {η : E → ℝ} (hη : ContDiff ℝ 2 η) :
    ∫ x in (Ω : Set E),
      ((φ : E → ℝ) x * ⟪∇ (χ : E → ℝ) x, ∇ η x⟫_ℝ +
       (χ : E → ℝ) x * ⟪∇ (φ : E → ℝ) x, ∇ η x⟫_ℝ +
       (φ : E → ℝ) x * (χ : E → ℝ) x * Δ η x) ∂μ = 0 := by
  let Φ : 𝓓(Ω, ℝ) := ⟨(φ : E → ℝ) * (χ : E → ℝ), φ.contDiff.mul χ.contDiff,
    φ.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans φ.tsupport_subset⟩
  have hΦ_eq : (Φ : E → ℝ) = (φ : E → ℝ) * (χ : E → ℝ) := TestFunction.coe_mk
  have hΦ_grad : ∀ x, ∇ (Φ : E → ℝ) x =
      (φ : E → ℝ) x • ∇ (χ : E → ℝ) x + (χ : E → ℝ) x • ∇ (φ : E → ℝ) x := fun x ↦ by
    have hf := (φ.contDiff.differentiable (by simp) x).hasFDerivAt.mul
      (χ.contDiff.differentiable (by simp) x).hasFDerivAt
    apply (toDual ℝ E).injective
    rw [toDual_gradient, hΦ_eq, hf.fderiv, map_add, map_smul, map_smul, toDual_gradient,
      toDual_gradient]
  have hibp := testFunction_ibp_laplacian (μ := μ) Ω Φ hη
  have hcomp : ∀ x ∉ (Ω : Set E),
      ((φ : E → ℝ) x * ⟪∇ (χ : E → ℝ) x, ∇ η x⟫_ℝ +
       (χ : E → ℝ) x * ⟪∇ (φ : E → ℝ) x, ∇ η x⟫_ℝ +
       (φ : E → ℝ) x * (χ : E → ℝ) x * Δ η x) = 0 := fun x hx ↦ by
    have h1 := φ.zero_on_compl hx
    have h2 := χ.zero_on_compl hx
    have h3 : ∇ (φ : E → ℝ) x = 0 := by
      have hnhd : (tsupport (φ : E → ℝ))ᶜ ∈ 𝓝 x :=
        (isClosed_tsupport (φ : E → ℝ)).isOpen_compl.mem_nhds fun h ↦ hx (φ.tsupport_subset h)
      have hev : (φ : E → ℝ) =ᶠ[𝓝 x] 0 :=
        Filter.mem_of_superset hnhd fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
      rw [_root_.gradient, hev.fderiv_eq]; simp
    have h4 : ∇ (χ : E → ℝ) x = 0 := by
      have hnhd : (tsupport (χ : E → ℝ))ᶜ ∈ 𝓝 x :=
        (isClosed_tsupport (χ : E → ℝ)).isOpen_compl.mem_nhds fun h ↦ hx (χ.tsupport_subset h)
      have hev : (χ : E → ℝ) =ᶠ[𝓝 x] 0 :=
        Filter.mem_of_superset hnhd fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
      rw [_root_.gradient, hev.fderiv_eq]; simp
    simp [h1, h2, h3, h4]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp]
  have heq : (fun x ↦ (φ : E → ℝ) x * ⟪∇ (χ : E → ℝ) x, ∇ η x⟫_ℝ +
      (χ : E → ℝ) x * ⟪∇ (φ : E → ℝ) x, ∇ η x⟫_ℝ +
      (φ : E → ℝ) x * (χ : E → ℝ) x * Δ η x) =
      fun x ↦ ⟪∇ (Φ : E → ℝ) x, ∇ η x⟫_ℝ + (Φ : E → ℝ) x * Δ η x := by
    ext x
    rw [hΦ_grad x, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rfl
  have hint1 : Integrable (fun x ↦ ⟪∇ (Φ : E → ℝ) x, ∇ η x⟫_ℝ) μ := by
    have hΦ1 : ContDiff ℝ 1 (Φ : E → ℝ) := Φ.contDiff.of_le (by simp)
    have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
    have hcont : Continuous (fun x ↦ ⟪∇ (Φ : E → ℝ) x, ∇ η x⟫_ℝ) :=
      (hΦ1.continuous_gradient one_ne_zero).inner (hη1.continuous_gradient one_ne_zero)
    have hsupp : HasCompactSupport (fun x ↦ ⟪∇ (Φ : E → ℝ) x, ∇ η x⟫_ℝ) := by
      refine HasCompactSupport.of_support_subset_isCompact Φ.hasCompactSupport fun x hx ↦ ?_
      by_contra hx0
      have hnhd : (tsupport (Φ : E → ℝ))ᶜ ∈ 𝓝 x :=
        (isClosed_tsupport (Φ : E → ℝ)).isOpen_compl.mem_nhds hx0
      have hev : (Φ : E → ℝ) =ᶠ[𝓝 x] 0 :=
        Filter.mem_of_superset hnhd fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
      have hgrad0 : ∇ (Φ : E → ℝ) x = 0 := by
        rw [_root_.gradient, hev.fderiv_eq]; simp
      exact hx (by dsimp only; rw [hgrad0, inner_zero_left])
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hint2 : Integrable (fun x ↦ (Φ : E → ℝ) x * Δ η x) μ :=
    Φ.integrable_smul (hη.continuous_laplacian.continuousOn.locallyIntegrableOn
      Ω.isOpen.measurableSet)
  rw [heq, integral_add hint1 hint2, hibp, neg_add_cancel]

/-- **Sobolev integration by parts** for `v, w ∈ W^{1,2}_0(\Omega)` against any `C²` scalar weight
`η : E → ℝ` whose gradient and Laplacian are bounded on `Ω`:
`∫_Ω (v ⟪∇w, ∇η⟫ + w ⟪∇v, ∇η⟫ + v w Δ η) ∂μ = 0`. -/
theorem integral_ibp_w1p0_bilin {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} (v w : TauCeti.W1p0 μ Ω 2) {η : E → ℝ} (hη : ContDiff ℝ 2 η)
    {M : ℝ} (hM : 0 ≤ M) (hgradM : ∀ x ∈ (Ω : Set E), ‖∇ η x‖ ≤ M)
    (hΔM : ∀ x ∈ (Ω : Set E), |Δ η x| ≤ M) :
    ∫ x in (Ω : Set E),
      (TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2) x *
          ⟪TauCeti.W1p.gradient (w : TauCeti.W1p μ Ω 2) x, ∇ η x⟫_ℝ +
        TauCeti.W1p.value (w : TauCeti.W1p μ Ω 2) x *
          ⟪TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω 2) x, ∇ η x⟫_ℝ +
        TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2) x *
          TauCeti.W1p.value (w : TauCeti.W1p μ Ω 2) x * Δ η x) ∂μ = 0 := by
  have hgrad_m : AEStronglyMeasurable (∇ η) (μ.restrict (Ω : Set E)) :=
    ((hη.of_le (by simp) : ContDiff ℝ 1 η).continuous_gradient one_ne_zero).aestronglyMeasurable
  have hΔ_m : AEStronglyMeasurable (Δ η) (μ.restrict (Ω : Set E)) :=
    hη.continuous_laplacian.aestronglyMeasurable
  let B : TauCeti.W1p μ Ω 2 → TauCeti.W1p μ Ω 2 → ℝ := fun a b ↦
    ⟪TauCeti.W1p.gradient b, lpSmulVecL Ω (∇ η) hgrad_m hM hgradM (TauCeti.W1p.value a)⟫_ℝ +
    ⟪TauCeti.W1p.gradient a, lpSmulVecL Ω (∇ η) hgrad_m hM hgradM (TauCeti.W1p.value b)⟫_ℝ +
    ⟪TauCeti.W1p.value a, lpMulL Ω (Δ η) hΔ_m hM hΔM (TauCeti.W1p.value b)⟫_ℝ
  have hB_eq : ∀ a b : TauCeti.W1p μ Ω 2,
      B a b = ∫ x in (Ω : Set E),
        (TauCeti.W1p.value a x * ⟪TauCeti.W1p.gradient b x, ∇ η x⟫_ℝ +
          TauCeti.W1p.value b x * ⟪TauCeti.W1p.gradient a x, ∇ η x⟫_ℝ +
          TauCeti.W1p.value a x * TauCeti.W1p.value b x * Δ η x) ∂μ := fun a b ↦ by
    dsimp only [B]
    rw [inner_gradient_lpSmulVecL_eq, inner_gradient_lpSmulVecL_eq, inner_lpMulL_eq_integral]
    have hi1 : Integrable (fun x ↦ TauCeti.W1p.value a x *
        ⟪TauCeti.W1p.gradient b x, ∇ η x⟫_ℝ) (μ.restrict (Ω : Set E)) := by
      simpa only [← real_inner_smul_right] using MeasureTheory.L2.integrable_inner
        (TauCeti.W1p.gradient b) (lpSmulVecL Ω (∇ η) hgrad_m hM hgradM (TauCeti.W1p.value a))
        |>.congr (by filter_upwards [coeFn_lpSmulVecL_ae Ω (∇ η) hgrad_m hM hgradM _] with x hx
                     rw [hx])
    have hi2 : Integrable (fun x ↦ TauCeti.W1p.value b x *
        ⟪TauCeti.W1p.gradient a x, ∇ η x⟫_ℝ) (μ.restrict (Ω : Set E)) := by
      simpa only [← real_inner_smul_right] using MeasureTheory.L2.integrable_inner
        (TauCeti.W1p.gradient a) (lpSmulVecL Ω (∇ η) hgrad_m hM hgradM (TauCeti.W1p.value b))
        |>.congr (by filter_upwards [coeFn_lpSmulVecL_ae Ω (∇ η) hgrad_m hM hgradM _] with x hx
                     rw [hx])
    have hi3 : Integrable (fun x ↦ Δ η x * ⟪TauCeti.W1p.value a x, TauCeti.W1p.value b x⟫_ℝ)
        (μ.restrict (Ω : Set E)) := by
      refine (MeasureTheory.L2.integrable_inner (TauCeti.W1p.value a)
        (lpMulL Ω (Δ η) hΔ_m hM hΔM (TauCeti.W1p.value b))).congr ?_
      filter_upwards [coeFn_lpMulL_ae (F := ℝ) Ω (Δ η) hΔ_m hM hΔM
        (TauCeti.W1p.value b)] with x hx
      rw [hx, real_inner_smul_right]
    have hi12 : Integrable (fun x ↦
        TauCeti.W1p.value a x * ⟪TauCeti.W1p.gradient b x, ∇ η x⟫_ℝ +
          TauCeti.W1p.value b x * ⟪TauCeti.W1p.gradient a x, ∇ η x⟫_ℝ)
        (μ.restrict (Ω : Set E)) := hi1.add hi2
    rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hB_test : ∀ φ χ : 𝓓(Ω, ℝ),
      B (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 φ) (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 χ) = 0 :=
    fun φ χ ↦ by
      rw [hB_eq]
      have hc : (fun x ↦
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 φ) x *
            ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 χ) x, ∇ η x⟫_ℝ +
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 χ) x *
            ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 φ) x, ∇ η x⟫_ℝ +
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 φ) x *
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 χ) x * Δ η x)
          =ᵐ[μ.restrict (Ω : Set E)]
          fun x ↦ (φ : E → ℝ) x * ⟪∇ (χ : E → ℝ) x, ∇ η x⟫_ℝ +
            (χ : E → ℝ) x * ⟪∇ (φ : E → ℝ) x, ∇ η x⟫_ℝ +
            (φ : E → ℝ) x * (χ : E → ℝ) x * Δ η x := by
        filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := μ) (Omega := Ω) (p := 2) φ,
          TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := μ) (Omega := Ω) (p := 2) χ,
          (TauCeti.W1p.gradient_ofTestFunctionₗ (mu := μ) (Omega := Ω) (p := 2) φ ▸
            TauCeti.gradientTestFunctionLp_apply_ae (mu := μ) (Omega := Ω) 2 φ),
          (TauCeti.W1p.gradient_ofTestFunctionₗ (mu := μ) (Omega := Ω) (p := 2) χ ▸
            TauCeti.gradientTestFunctionLp_apply_ae (mu := μ) (Omega := Ω) 2 χ)]
          with x hφv hχv hφg hχg
        rw [hφv, hχv, hφg, hχg]
      rw [integral_congr_ae hc]
      exact testFunction_ibp_bilin (μ := μ) Ω φ χ hη
  have hB_cont_right : ∀ a : TauCeti.W1p μ Ω 2, Continuous fun b : TauCeti.W1p μ Ω 2 ↦ B a b :=
    fun a ↦ by
      simp only [B, ← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.valueL_apply]
      fun_prop
  have hB_cont_left : ∀ b : TauCeti.W1p μ Ω 2, Continuous fun a : TauCeti.W1p μ Ω 2 ↦ B a b :=
    fun b ↦ by
      simp only [B, ← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.valueL_apply]
      fun_prop
  have hB_half : ∀ φ : 𝓓(Ω, ℝ), ∀ b ∈ TauCeti.w1p0Submodule μ Ω 2,
      B (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 φ) b = 0 := fun φ b hb ↦
    TauCeti.w1p0Submodule_subset_of_isClosed
      (isClosed_singleton.preimage (hB_cont_right _)) (fun χ ↦ hB_test φ χ) hb
  have hB_full := TauCeti.w1p0Submodule_subset_of_isClosed
    (isClosed_singleton.preimage (hB_cont_left (w : TauCeti.W1p μ Ω 2)))
    (fun φ ↦ hB_half φ (w : TauCeti.W1p μ Ω 2) w.2) v.2
  rw [← hB_eq (v : TauCeti.W1p μ Ω 2) (w : TauCeti.W1p μ Ω 2)]
  exact hB_full

/-- Quadratic form of `integral_ibp_w1p0_bilin` for `v ∈ W^{1,2}_0(\Omega)`:
`∫_Ω v ⟪∇v, ∇η⟫ ∂μ = -(1 / 2) ∫_Ω v² Δ η ∂μ`. -/
theorem integral_ibp_w1p0_sq {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} (v : TauCeti.W1p0 μ Ω 2) {η : E → ℝ} (hη : ContDiff ℝ 2 η)
    {M : ℝ} (hM : 0 ≤ M) (hgradM : ∀ x ∈ (Ω : Set E), ‖∇ η x‖ ≤ M)
    (hΔM : ∀ x ∈ (Ω : Set E), |Δ η x| ≤ M) :
    ∫ x in (Ω : Set E),
      TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2) x *
        ⟪TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω 2) x, ∇ η x⟫_ℝ ∂μ =
      -(1 / 2 : ℝ) * ∫ x in (Ω : Set E),
        TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2) x ^ 2 * Δ η x ∂μ := by
  have hgrad_m : AEStronglyMeasurable (∇ η) (μ.restrict (Ω : Set E)) :=
    ((hη.of_le (by simp) : ContDiff ℝ 1 η).continuous_gradient one_ne_zero).aestronglyMeasurable
  have hΔ_m : AEStronglyMeasurable (Δ η) (μ.restrict (Ω : Set E)) :=
    hη.continuous_laplacian.aestronglyMeasurable
  have hi1 : Integrable (fun x ↦ TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2) x *
      ⟪TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω 2) x, ∇ η x⟫_ℝ) (μ.restrict (Ω : Set E)) := by
    simpa only [← real_inner_smul_right] using MeasureTheory.L2.integrable_inner
      (TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω 2))
      (lpSmulVecL Ω (∇ η) hgrad_m hM hgradM (TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2)))
      |>.congr (by filter_upwards [coeFn_lpSmulVecL_ae Ω (∇ η) hgrad_m hM hgradM _] with x hx
                   rw [hx])
  have hi2 : Integrable (fun x ↦ TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2) x ^ 2 * Δ η x)
      (μ.restrict (Ω : Set E)) := by
    simpa only [RCLike.inner_apply, conj_trivial] using
      MeasureTheory.L2.integrable_inner (TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2))
        (lpMulL Ω (Δ η) hΔ_m hM hΔM (TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2)))
        |>.congr (by
          filter_upwards [coeFn_lpMulL_ae (F := ℝ) Ω (Δ η) hΔ_m hM hΔM
            (TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2))] with x hx
          rw [hx]; simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]; ring)
  have hbilin := integral_ibp_w1p0_bilin v v hη hM hgradM hΔM
  have heq : ∫ x in (Ω : Set E),
      (TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2) x *
          ⟪TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω 2) x, ∇ η x⟫_ℝ +
        TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2) x *
          ⟪TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω 2) x, ∇ η x⟫_ℝ +
        TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2) x * Δ η x) ∂μ =
      2 * (∫ x in (Ω : Set E),
        TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2) x *
          ⟪TauCeti.W1p.gradient (v : TauCeti.W1p μ Ω 2) x, ∇ η x⟫_ℝ ∂μ) +
        ∫ x in (Ω : Set E),
          TauCeti.W1p.value (v : TauCeti.W1p μ Ω 2) x ^ 2 * Δ η x ∂μ := by
    rw [← integral_const_mul, ← integral_add (hi1.const_mul 2) hi2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
  linarith

end FiniteDimIBP

end SobolevIBP

end LpMulAndIBP

/-! ### Localized forcing and inhomogeneous weak PDE for cutoff solutions -/

section LocalizedPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_lpInnerGrad {Ω B : Opens E} {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (v : Lp E 2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E))) :
    MemLp (fun x ↦ 2 * ⟪∇ ψ x, v x⟫_ℝ) 2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) := by
  have hsub : ((Ω ⊓ B : Opens E) : Set E) ⊆ (Ω : Set E) := SetLike.coe_subset_coe.mpr inf_le_left
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  refine MemLp.of_le ((Lp.memLp v).const_smul (2 * M))
    (aestronglyMeasurable_const.mul
      ((hψ2.continuous_gradient (by norm_num)).aestronglyMeasurable.inner
        (Lp.aestronglyMeasurable v))) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (Ω ⊓ B).isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
    Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hgradM x (hsub hx)) (norm_nonneg _))) zero_le_two

private lemma memLp_cutoffForcing {Ω B : Opens E} {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hΔM : ∀ x ∈ Ω, |Δ ψ x| ≤ M)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set E))) (u : TauCeti.W1p0 volume Ω 2) :
    MemLp (fun x ↦ ψ x * g x -
        2 * ⟪∇ ψ x, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ -
        Δ ψ x * TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x)
      2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) := by
  have hsub : ((Ω ⊓ B : Opens E) : Set E) ⊆ (Ω : Set E) := SetLike.coe_subset_coe.mpr inf_le_left
  have hle : volume.restrict ((Ω ⊓ B : Opens E) : Set E) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono hsub le_rfl
  have hg_mem := (Lp.memLp g).mono_measure hle
  have hu_mem := (Lp.memLp (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2))).mono_measure hle
  have hgu_mem := (Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))).mono_measure hle
  have hmem := ae_restrict_mem (μ := volume) (Ω ⊓ B).isOpen.measurableSet
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hΔc : Continuous (Δ ψ) := hψ2.continuous_laplacian
  have ht1 : MemLp (fun x ↦ ψ x * g x) 2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    MemLp.of_le (hg_mem.const_mul M)
      (hψ.continuous.aestronglyMeasurable.mul hg_mem.aestronglyMeasurable)
      (hmem.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hψM x (hsub hx)) (abs_nonneg _))
  have ht2 : MemLp (fun x ↦ 2 * ⟪∇ ψ x, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ)
      2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    MemLp.of_le (hgu_mem.const_smul (2 * M))
      (aestronglyMeasurable_const.mul
        ((hψ2.continuous_gradient (by norm_num)).aestronglyMeasurable.inner
          hgu_mem.aestronglyMeasurable))
      (hmem.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
          Pi.smul_apply, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hgradM x (hsub hx)) (norm_nonneg _))) zero_le_two)
  have ht3 : MemLp (fun x ↦ Δ ψ x * TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x)
      2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    MemLp.of_le (hu_mem.const_mul M)
      (hΔc.aestronglyMeasurable.mul hu_mem.aestronglyMeasurable)
      (hmem.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hΔM x (hsub hx)) (abs_nonneg _))
  exact (ht1.sub ht2).sub ht3

/-- Localized inhomogeneous forcing `ψ g - 2 ⟪∇ψ, ∇u⟫ - (Δψ) u` in `L²(Ω ⊓ B)` for
`ψ u` when `∂_t u - Δ u = g` on `Ω`. -/
def cutoffForcingLp (Ω B : Opens E) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hΔM : ∀ x ∈ Ω, |Δ ψ x| ≤ M)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set E))) (u : TauCeti.W1p0 volume Ω 2) :
    Lp ℝ 2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
  (memLp_cutoffForcing hψ hM hψM hgradM hΔM g u).toLp _

/-- Almost-everywhere representative of `cutoffForcingLp` on `Ω ⊓ B`. -/
theorem coeFn_cutoffForcingLp_ae (Ω B : Opens E) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hΔM : ∀ x ∈ Ω, |Δ ψ x| ≤ M)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set E))) (u : TauCeti.W1p0 volume Ω 2) :
    cutoffForcingLp Ω B hψ hM hψM hgradM hΔM g u =ᵐ[volume.restrict ((Ω ⊓ B : Opens E) : Set E)]
      fun x ↦ ψ x * g x -
        2 * ⟪∇ ψ x, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ -
        Δ ψ x * TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x :=
  MemLp.coeFn_toLp _

private def lpInnerGradL (Ω B : Opens E) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) :
    Lp E 2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) →L[ℝ]
      Lp ℝ 2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
  let hsub : ((Ω ⊓ B : Opens E) : Set E) ⊆ (Ω : Set E) := SetLike.coe_subset_coe.mpr inf_le_left
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_lpInnerGrad hψ hM hgradM v).toLp _
      map_add' := fun v₁ v₂ ↦ Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp (memLp_lpInnerGrad hψ hM hgradM (v₁ + v₂)),
          MemLp.coeFn_toLp (memLp_lpInnerGrad hψ hM hgradM v₁),
          MemLp.coeFn_toLp (memLp_lpInnerGrad hψ hM hgradM v₂),
          Lp.coeFn_add v₁ v₂,
          Lp.coeFn_add ((memLp_lpInnerGrad hψ hM hgradM v₁).toLp _)
            ((memLp_lpInnerGrad hψ hM hgradM v₂).toLp _)] with x h12 h1 h2 ha1 ha2
        rw [ha2, Pi.add_apply, h12, h1, h2, ha1, Pi.add_apply, inner_add_right, mul_add])
      map_smul' := fun c v ↦ Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp (memLp_lpInnerGrad hψ hM hgradM (c • v)),
          MemLp.coeFn_toLp (memLp_lpInnerGrad hψ hM hgradM v),
          Lp.coeFn_smul c v,
          Lp.coeFn_smul c ((memLp_lpInnerGrad hψ hM hgradM v).toLp _)] with x hc h1 hs1 hs2
        rw [RingHom.id_apply, hs2, Pi.smul_apply, hc, h1, hs1, Pi.smul_apply,
          real_inner_smul_right, smul_eq_mul]; ring) }
    (2 * M) fun v ↦ by
      have hle' : ‖(memLp_lpInnerGrad hψ hM hgradM v).toLp _‖ ≤ ‖(2 * M) • v‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_lpInnerGrad hψ hM hgradM v),
          Lp.coeFn_smul (2 * M) v,
          ae_restrict_mem (μ := volume) (Ω ⊓ B).isOpen.measurableSet] with x hx hsmul hxO
        rw [hx, hsmul, Pi.smul_apply, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hgradM x (hsub hxO)) (norm_nonneg _))) zero_le_two
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M)] using hle'

private lemma coeFn_lpInnerGradL_ae (Ω B : Opens E) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (v : Lp E 2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E))) :
    lpInnerGradL Ω B hψ hM hgradM v =ᵐ[volume.restrict ((Ω ⊓ B : Opens E) : Set E)]
      fun x ↦ 2 * ⟪∇ ψ x, v x⟫_ℝ :=
  (memLp_lpInnerGrad hψ hM hgradM v).coeFn_toLp

private lemma continuous_cutoffForcingLp (Ω B : Opens E) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hΔM : ∀ x ∈ Ω, |Δ ψ x| ≤ M) :
    Continuous fun p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × TauCeti.W1p0 volume Ω 2 ↦
      cutoffForcingLp Ω B hψ hM hψM hgradM hΔM p.1 p.2 := by
  have hle : volume.restrict ((Ω ⊓ B : Opens E) : Set E) ≤ (1 : ENNReal) •
      volume.restrict (Ω : Set E) := by
    simpa only [one_smul] using
      Measure.restrict_mono (SetLike.coe_subset_coe.mpr inf_le_left) le_rfl
  let resR : Lp ℝ 2 (volume.restrict (Ω : Set E)) →L[ℝ]
      Lp ℝ 2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hle
  let resE : Lp E 2 (volume.restrict (Ω : Set E)) →L[ℝ]
      Lp E 2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hle
  have hsub : ((Ω ⊓ B : Opens E) : Set E) ⊆ (Ω : Set E) := SetLike.coe_subset_coe.mpr inf_le_left
  have hΔc : Continuous (Δ ψ) := (hψ.of_le (by simp) : ContDiff ℝ 2 ψ).continuous_laplacian
  let m1 : Lp ℝ 2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) →L[ℝ]
      Lp ℝ 2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    lpMulL (Ω ⊓ B) ψ hψ.continuous.aestronglyMeasurable hM fun x hx ↦ hψM x (hsub hx)
  let m3 : Lp ℝ 2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) →L[ℝ]
      Lp ℝ 2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    lpMulL (Ω ⊓ B) (Δ ψ) hΔc.aestronglyMeasurable hM fun x hx ↦ hΔM x (hsub hx)
  let m2 := lpInnerGradL Ω B hψ hM hgradM
  let uGrad : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp E 2 (volume.restrict (Ω : Set E)) :=
    TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL
  have heq : (fun p : Lp ℝ 2 (volume.restrict (Ω : Set E)) × TauCeti.W1p0 volume Ω 2 ↦
        cutoffForcingLp Ω B hψ hM hψM hgradM hΔM p.1 p.2) =
      fun p ↦ m1 (resR p.1) - m2 (resE (uGrad p.2)) - m3 (resR (TauCeti.W1p0.valueL p.2)) := by
    ext1 ⟨g, u⟩
    apply Lp.ext
    filter_upwards [coeFn_cutoffForcingLp_ae Ω B hψ hM hψM hgradM hΔM g u,
      Lp.coeFn_sub (m1 (resR g) - m2 (resE (uGrad u))) (m3 (resR (TauCeti.W1p0.valueL u))),
      Lp.coeFn_sub (m1 (resR g)) (m2 (resE (uGrad u))),
      coeFn_lpMulL_ae (F := ℝ) (Ω ⊓ B) ψ hψ.continuous.aestronglyMeasurable hM
        (fun x hx ↦ hψM x (hsub hx)) (resR g),
      coeFn_lpMulL_ae (F := ℝ) (Ω ⊓ B) (Δ ψ) hΔc.aestronglyMeasurable hM
        (fun x hx ↦ hΔM x (hsub hx)) (resR (TauCeti.W1p0.valueL u)),
      coeFn_lpInnerGradL_ae Ω B hψ hM hgradM (resE (uGrad u)),
      Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (by simp) hle g,
      Lp.coeFn_LpToLpOfMeasureLeSMul (E := E) (p := 2) (by simp) hle (uGrad u),
      Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (by simp) hle (TauCeti.W1p0.valueL u)]
      with x hcf hs1 hs2 hm1 hm3 hm2 hr1 hr2 hr3
    rw [hcf, hs1, Pi.sub_apply, hs2, Pi.sub_apply, hm1, hm3, hm2, hr1, hr2, hr3, smul_eq_mul,
      smul_eq_mul, TauCeti.W1p0.valueL_apply]
    simp only [uGrad, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, TauCeti.W1p.gradientL_apply]
  rw [heq]
  exact (((m1.comp resR).continuous.comp continuous_fst).sub
    ((m2.comp (resE.comp uGrad)).continuous.comp continuous_snd)).sub
    ((m3.comp (resR.comp TauCeti.W1p0.valueL)).continuous.comp continuous_snd)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma memLp_two_integrable_mul {ν : Measure E} {a b : E → ℝ}
    (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) : Integrable (fun x ↦ a x * b x) ν := by
  refine (MeasureTheory.L2.integrable_inner (ha.toLp a) (hb.toLp b)).congr ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hax hbx
  rw [hax, hbx]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma cutoff_weak_pde_val_inner {Ω B : Opens E} {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hts : tsupport ψ ⊆ (B : Set E))
    (u' : TauCeti.W1p0 volume Ω 2) (w : TauCeti.W1p0 volume (Ω ⊓ B) 2) :
    ⟪TauCeti.W1p0.valueL (w1p0CutoffRestrictL 2 hψ hM hψM hgradM hts u'),
        TauCeti.W1p0.valueL w⟫_ℝ =
      ⟪TauCeti.W1p0.valueL u',
        TauCeti.W1p0.valueL (w1p0ContDiffSMulL Ω 2 ψ hψ hM hψM hgradM
          (TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ B ≤ Ω) w))⟫_ℝ := by
  have hmeas : MeasurableSet ((Ω ⊓ B : Opens E) : Set E) := (Ω ⊓ B).isOpen.measurableSet
  have hsub : ((Ω ⊓ B : Opens E) : Set E) ⊆ (Ω : Set E) := SetLike.coe_subset_coe.mpr inf_le_left
  have hlhs :
      ⟪TauCeti.W1p0.valueL (w1p0CutoffRestrictL 2 hψ hM hψM hgradM hts u'),
          TauCeti.W1p0.valueL w⟫_ℝ =
        ∫ x in ((Ω ⊓ B : Opens E) : Set E),
          (ψ x * TauCeti.W1p.value (u' : TauCeti.W1p volume Ω 2) x) *
            TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [value_w1p0CutoffRestrictL_ae 2 hψ hM hψM hgradM hts u'] with x hx
    rw [TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply, hx]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hrhs :
      ⟪TauCeti.W1p0.valueL u',
          TauCeti.W1p0.valueL (w1p0ContDiffSMulL Ω 2 ψ hψ hM hψM hgradM
            (TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ B ≤ Ω) w))⟫_ℝ =
        ∫ x in ((Ω ⊓ B : Opens E) : Set E),
          (ψ x * TauCeti.W1p.value (u' : TauCeti.W1p volume Ω 2) x) *
            TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x := by
    have hcongr :
        ⟪TauCeti.W1p0.valueL u',
            TauCeti.W1p0.valueL (w1p0ContDiffSMulL Ω 2 ψ hψ hM hψM hgradM
              (TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ B ≤ Ω) w))⟫_ℝ =
          ∫ x in (Ω : Set E), ((Ω ⊓ B : Opens E) : Set E).indicator (fun x ↦
            (ψ x * TauCeti.W1p.value (u' : TauCeti.W1p volume Ω 2) x) *
              TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x) x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [value_w1p0ContDiffSMulL_ae Ω 2 ψ hψ hM hψM hgradM
          (TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ B ≤ Ω) w),
        TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hmeas.nullMeasurableSet hsub
          (TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2))] with x hv hwe
      rw [TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply, hv,
        TauCeti.W1p0.value_extendByZeroL, hwe]
      by_cases hx : x ∈ ((Ω ⊓ B : Opens E) : Set E)
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        simp only [RCLike.inner_apply, conj_trivial]; ring
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
        simp only [RCLike.inner_apply, conj_trivial, mul_zero, zero_mul]
    rwa [setIntegral_indicator hmeas, inter_eq_right.mpr hsub] at hcongr
  exact hlhs.trans hrhs.symm

private lemma cutoff_weak_pde_grad_diff {Ω B : Opens E} {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hts : tsupport ψ ⊆ (B : Set E))
    (u : TauCeti.W1p0 volume Ω 2) (w : TauCeti.W1p0 volume (Ω ⊓ B) 2) :
    ⟪TauCeti.W1p.gradient (w1p0CutoffRestrictL 2 hψ hM hψM hgradM hts u :
        TauCeti.W1p volume (Ω ⊓ B) 2),
        TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2)⟫_ℝ -
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (w1p0ContDiffSMulL Ω 2 ψ hψ hM hψM hgradM
          (TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ B ≤ Ω) w) :
          TauCeti.W1p volume Ω 2)⟫_ℝ =
      ∫ x in ((Ω ⊓ B : Opens E) : Set E),
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x *
            ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x, ∇ ψ x⟫_ℝ -
          TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x *
            ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x, ∇ ψ x⟫_ℝ) := by
  have hmeas : MeasurableSet ((Ω ⊓ B : Opens E) : Set E) := (Ω ⊓ B).isOpen.measurableSet
  have hsub : ((Ω ⊓ B : Opens E) : Set E) ⊆ (Ω : Set E) := SetLike.coe_subset_coe.mpr inf_le_left
  have hmono : ae (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) ≤
      ae (volume.restrict (Ω : Set E)) :=
    ae_mono (Measure.restrict_mono hsub le_rfl)
  let wext := TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ B ≤ Ω) w
  let v := w1p0ContDiffSMulL Ω 2 ψ hψ hM hψM hgradM wext
  have hvw_grad : (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) : E → E) =ᵐ[volume.restrict
      (Ω : Set E)]
      ((Ω ⊓ B : Opens E) : Set E).indicator (fun x ↦
        ψ x • TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x +
          TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x • ∇ ψ x) := by
    filter_upwards [gradient_w1p0ContDiffSMulL_ae Ω 2 ψ hψ hM hψM hgradM wext,
      TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hmeas.nullMeasurableSet hsub
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2)),
      TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hmeas.nullMeasurableSet hsub
        (TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2))] with x hgv hge hve
    rw [hgv, TauCeti.W1p0.gradient_extendByZeroL, TauCeti.W1p0.value_extendByZeroL, hge, hve]
    by_cases hx : x ∈ ((Ω ⊓ B : Opens E) : Set E)
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx,
        smul_zero, zero_smul, add_zero]
  have hiA : Integrable (fun x ↦
      ⟪TauCeti.W1p.gradient (w1p0CutoffRestrictL 2 hψ hM hψM hgradM hts u :
          TauCeti.W1p volume (Ω ⊓ B) 2) x,
        TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x⟫_ℝ)
      (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    MeasureTheory.L2.integrable_inner _ _
  have hiB : Integrable (fun x ↦
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
        ψ x • TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x +
          TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x • ∇ ψ x⟫_ℝ)
      (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) := by
    have hiB0 : Integrable (fun x ↦
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ)
        (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
      (MeasureTheory.L2.integrable_inner
        (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))
        (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2))).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    refine hiB0.congr ?_
    filter_upwards [hvw_grad.filter_mono hmono, ae_restrict_mem hmeas] with x hgv hx
    rw [hgv, indicator_of_mem hx]
  have heqB : ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2),
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
      ∫ x in ((Ω ⊓ B : Opens E) : Set E),
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
          ψ x • TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x +
            TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x • ∇ ψ x⟫_ℝ := by
    have hcongr : ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ∫ x in (Ω : Set E), ((Ω ⊓ B : Opens E) : Set E).indicator (fun x ↦
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
            ψ x • TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x +
              TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x • ∇ ψ x⟫_ℝ) x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hvw_grad] with x hgv
      rw [hgv]
      by_cases hx : x ∈ ((Ω ⊓ B : Opens E) : Set E)
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, inner_zero_right]
    rwa [setIntegral_indicator hmeas, inter_eq_right.mpr hsub] at hcongr
  rw [MeasureTheory.L2.inner_def, heqB, ← integral_sub hiA hiB]
  refine integral_congr_ae ?_
  filter_upwards [gradient_w1p0CutoffRestrictL_ae 2 hψ hM hψM hgradM hts u] with x hKg
  rw [hKg]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (∇ ψ x) (TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x)]
  ring

private lemma cutoff_weak_pde_forcing_diff {Ω B : Opens E} {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hΔM : ∀ x ∈ Ω, |Δ ψ x| ≤ M)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set E))) (u : TauCeti.W1p0 volume Ω 2)
    (w : TauCeti.W1p0 volume (Ω ⊓ B) 2) :
    ∫ x in ((Ω ⊓ B : Opens E) : Set E),
      ((ψ x * g x -
          2 * ⟪∇ ψ x, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ -
          Δ ψ x * TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) *
          TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x) =
      (∫ x in ((Ω ⊓ B : Opens E) : Set E),
          (ψ x * g x) * TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x) +
        ((∫ x in ((Ω ⊓ B : Opens E) : Set E),
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x *
              ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x, ∇ ψ x⟫_ℝ -
            TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x *
              ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x, ∇ ψ x⟫_ℝ)) -
          ∫ x in ((Ω ⊓ B : Opens E) : Set E),
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x *
                ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x, ∇ ψ x⟫_ℝ +
              TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x *
                ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x, ∇ ψ x⟫_ℝ +
              TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x *
                TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x * Δ ψ x)) := by
  have hsub : ((Ω ⊓ B : Opens E) : Set E) ⊆ (Ω : Set E) := SetLike.coe_subset_coe.mpr inf_le_left
  have hle : volume.restrict ((Ω ⊓ B : Opens E) : Set E) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono hsub le_rfl
  have hmem := ae_restrict_mem (μ := volume) (Ω ⊓ B).isOpen.measurableSet
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hψg_mem : MemLp (fun x ↦ ψ x * g x) 2 (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    MemLp.of_le ((Lp.memLp g).mono_measure hle |>.const_mul M)
      (hψ.continuous.aestronglyMeasurable.mul
        ((Lp.memLp g).mono_measure hle).aestronglyMeasurable)
      (hmem.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hψM x (hsub hx)) (abs_nonneg _))
  have hu_mem : MemLp (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)) 2
      (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    (Lp.memLp (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2))).mono_measure hle
  have hgu_mem : MemLp (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)) 2
      (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    (Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))).mono_measure hle
  have hw_mem : MemLp (TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2)) 2
      (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    Lp.memLp _
  have hgw_mem : MemLp (TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2)) 2
      (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    Lp.memLp _
  have hgwψ_mem : MemLp (fun x ↦
      ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x, ∇ ψ x⟫_ℝ) 2
      (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    MemLp.of_le (hgw_mem.const_smul M)
      (hgw_mem.aestronglyMeasurable.inner
        (hψ2.continuous_gradient (by norm_num)).aestronglyMeasurable)
      (hmem.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hgradM x (hsub hx)) (norm_nonneg _)) |>.trans_eq
          (mul_comm _ _))
  have hguψ_mem : MemLp (fun x ↦
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x, ∇ ψ x⟫_ℝ) 2
      (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    MemLp.of_le (hgu_mem.const_smul M)
      (hgu_mem.aestronglyMeasurable.inner
        (hψ2.continuous_gradient (by norm_num)).aestronglyMeasurable)
      (hmem.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hgradM x (hsub hx)) (norm_nonneg _)) |>.trans_eq
          (mul_comm _ _))
  have huΔ_mem : MemLp (fun x ↦
      TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x * Δ ψ x) 2
      (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    MemLp.of_le (hu_mem.const_mul M)
      (hu_mem.aestronglyMeasurable.mul hψ2.continuous_laplacian.aestronglyMeasurable)
      (hmem.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hΔM x (hsub hx)) (abs_nonneg _))
  have hi_g := memLp_two_integrable_mul hψg_mem hw_mem
  have hi_uw := memLp_two_integrable_mul hu_mem hgwψ_mem
  have hi_wu := memLp_two_integrable_mul hw_mem hguψ_mem
  have hi_uΔ := memLp_two_integrable_mul huΔ_mem hw_mem
  have hi_sub : Integrable (fun x ↦
      TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x *
          ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x, ∇ ψ x⟫_ℝ -
        TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x *
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x, ∇ ψ x⟫_ℝ)
      (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) := hi_uw.sub hi_wu
  have hi_sum : Integrable (fun x ↦
      TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x *
          ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x, ∇ ψ x⟫_ℝ +
        TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x *
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x, ∇ ψ x⟫_ℝ +
        TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x *
          TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x * Δ ψ x)
      (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) :=
    (hi_uw.add hi_wu).add (hi_uΔ.congr (.of_forall fun x ↦ by ring))
  have hi_mid : Integrable (fun x ↦
      (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x *
          ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x, ∇ ψ x⟫_ℝ -
        TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x *
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x, ∇ ψ x⟫_ℝ) -
      (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x *
          ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x, ∇ ψ x⟫_ℝ +
        TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x *
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x, ∇ ψ x⟫_ℝ +
        TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x *
          TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x * Δ ψ x))
      (volume.restrict ((Ω ⊓ B : Opens E) : Set E)) := hi_sub.sub hi_sum
  rw [← integral_sub hi_sub hi_sum, ← integral_add hi_g hi_mid]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm (∇ ψ x) (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x)]; ring

private lemma cutoff_weak_pde_rhs_inner {Ω B : Opens E} {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set E))) (w : TauCeti.W1p0 volume (Ω ⊓ B) 2) :
    ⟪g, TauCeti.W1p0.valueL (w1p0ContDiffSMulL Ω 2 ψ hψ hM hψM hgradM
        (TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ B ≤ Ω) w))⟫_ℝ =
      ∫ x in ((Ω ⊓ B : Opens E) : Set E),
        (ψ x * g x) * TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x := by
  have hmeas : MeasurableSet ((Ω ⊓ B : Opens E) : Set E) := (Ω ⊓ B).isOpen.measurableSet
  have hsub : ((Ω ⊓ B : Opens E) : Set E) ⊆ (Ω : Set E) := SetLike.coe_subset_coe.mpr inf_le_left
  have hcongr :
      ⟪g, TauCeti.W1p0.valueL (w1p0ContDiffSMulL Ω 2 ψ hψ hM hψM hgradM
          (TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ B ≤ Ω) w))⟫_ℝ =
        ∫ x in (Ω : Set E), ((Ω ⊓ B : Opens E) : Set E).indicator (fun x ↦
          (ψ x * g x) * TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x) x := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [value_w1p0ContDiffSMulL_ae Ω 2 ψ hψ hM hψM hgradM
        (TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ B ≤ Ω) w),
      TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hmeas.nullMeasurableSet hsub
        (TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2))] with x hv hwe
    rw [TauCeti.W1p0.valueL_apply, hv, TauCeti.W1p0.value_extendByZeroL, hwe]
    by_cases hx : x ∈ ((Ω ⊓ B : Opens E) : Set E)
    · simp only [hx, indicator_of_mem, RCLike.inner_apply, conj_trivial]; ring
    · simp only [hx, not_false_eq_true, indicator_of_notMem, mul_zero, inner_zero_right]
  rwa [setIntegral_indicator hmeas, inter_eq_right.mpr hsub] at hcongr

private lemma cutoff_weak_pde_ibp_inter {Ω B : Opens E} {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hΔM : ∀ x ∈ Ω, |Δ ψ x| ≤ M)
    (u : TauCeti.W1p0 volume Ω 2) (w : TauCeti.W1p0 volume (Ω ⊓ B) 2) :
    ∫ x in ((Ω ⊓ B : Opens E) : Set E),
      (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x *
          ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x, ∇ ψ x⟫_ℝ +
        TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x *
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x, ∇ ψ x⟫_ℝ +
        TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x *
          TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x * Δ ψ x) = 0 := by
  have hmeas : MeasurableSet ((Ω ⊓ B : Opens E) : Set E) := (Ω ⊓ B).isOpen.measurableSet
  have hsub : ((Ω ⊓ B : Opens E) : Set E) ⊆ (Ω : Set E) := SetLike.coe_subset_coe.mpr inf_le_left
  have hibp_raw := integral_ibp_w1p0_bilin u
    (TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ B ≤ Ω) w) (hψ.of_le (by simp)) hM hgradM hΔM
  have hcongr : ∫ x in (Ω : Set E), ((Ω ⊓ B : Opens E) : Set E).indicator (fun x ↦
      TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x *
          ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2) x, ∇ ψ x⟫_ℝ +
        TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x *
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x, ∇ ψ x⟫_ℝ +
        TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x *
          TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x * Δ ψ x) x = 0 := by
    rw [← hibp_raw]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hmeas.nullMeasurableSet hsub
        (TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2)),
      TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hmeas.nullMeasurableSet hsub
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2))] with x hwe hge
    rw [TauCeti.W1p0.value_extendByZeroL, TauCeti.W1p0.gradient_extendByZeroL, hwe, hge]
    by_cases hx : x ∈ ((Ω ⊓ B : Opens E) : Set E)
    · simp only [hx, indicator_of_mem]
    · simp only [hx, not_false_eq_true, indicator_of_notMem, inner_zero_left, mul_zero, zero_mul,
        add_zero]
  rwa [setIntegral_indicator hmeas, inter_eq_right.mpr hsub] at hcongr

/-- **Pointwise localized weak PDE on `Ω ⊓ B`**: if `uV : ℝ → W^{1,2}_0(Ω)` satisfies
`HasDerivAt uV (uV' t) t` and the weak PDE `⟪uV' t, v⟫ + ⟪∇ uV t, ∇ v⟫ = ⟪g t, v⟫` on `Ω`,
then `z := w1p0CutoffRestrictL ∘ uV` satisfies `HasDerivAt z (z' t) t` and the localized weak PDE
`⟪z' t, w⟫ + ⟪∇(z t), ∇ w⟫ = ⟪cutoffForcingLp Ω B ψ (g t) (uV t), w⟫` for all
`w ∈ W^{1,2}_0(Ω ⊓ B)`. -/
theorem hasDerivAt_w1p0CutoffRestrictL_weak_pde {Ω B : Opens E} {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hΔM : ∀ x ∈ Ω, |Δ ψ x| ≤ M)
    (hts : tsupport ψ ⊆ (B : Set E))
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {g : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))} {t : ℝ}
    (hderiv : HasDerivAt uV (uV' t) t)
    (hpde : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪g t, TauCeti.W1p0.valueL v⟫_ℝ) :
    HasDerivAt (fun τ ↦ w1p0CutoffRestrictL 2 hψ hM hψM hgradM hts (uV τ))
        (w1p0CutoffRestrictL 2 hψ hM hψM hgradM hts (uV' t)) t ∧
    ∀ w : TauCeti.W1p0 volume (Ω ⊓ B) 2,
      ⟪TauCeti.W1p0.valueL (w1p0CutoffRestrictL 2 hψ hM hψM hgradM hts (uV' t)),
          TauCeti.W1p0.valueL w⟫_ℝ +
        ⟪TauCeti.W1p.gradient (w1p0CutoffRestrictL 2 hψ hM hψM hgradM hts (uV t) :
            TauCeti.W1p volume (Ω ⊓ B) 2),
          TauCeti.W1p.gradient (w : TauCeti.W1p volume (Ω ⊓ B) 2)⟫_ℝ =
        ⟪cutoffForcingLp Ω B hψ hM hψM hgradM hΔM (g t) (uV t),
          TauCeti.W1p0.valueL w⟫_ℝ := by
  refine ⟨(w1p0CutoffRestrictL (Ω := Ω) (B := B) 2 hψ hM hψM hgradM hts).hasFDerivAt.comp_hasDerivAt
    t hderiv, fun w ↦ ?_⟩
  have h1 := cutoff_weak_pde_val_inner hψ hM hψM hgradM hts (uV' t) w
  have h2 := cutoff_weak_pde_rhs_inner hψ hM hψM hgradM (g t) w
  have h3 := cutoff_weak_pde_grad_diff hψ hM hψM hgradM hts (uV t) w
  have hibp := cutoff_weak_pde_ibp_inter hψ hM hgradM hΔM (uV t) w
  have hdiff := cutoff_weak_pde_forcing_diff hψ hM hψM hgradM hΔM (g t) (uV t) w
  have hpde_v := hpde (w1p0ContDiffSMulL Ω 2 ψ hψ hM hψM hgradM
    (TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ B ≤ Ω) w))
  have h4 : ⟪cutoffForcingLp Ω B hψ hM hψM hgradM hΔM (g t) (uV t),
        TauCeti.W1p0.valueL w⟫_ℝ =
      ∫ x in ((Ω ⊓ B : Opens E) : Set E),
        (ψ x * (g t) x -
          2 * ⟪∇ ψ x, TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2) x⟫_ℝ -
          Δ ψ x * TauCeti.W1p.value (uV t : TauCeti.W1p volume Ω 2) x) *
          TauCeti.W1p.value (w : TauCeti.W1p volume (Ω ⊓ B) 2) x := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_cutoffForcingLp_ae Ω B hψ hM hψM hgradM hΔM (g t) (uV t)] with x hx
    rw [hx, TauCeti.W1p0.valueL_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  linarith [h1, hpde_v, h2, h3, h4, hdiff, hibp]

/-- Time-shifted localized weak Dirichlet heat evolution on `(0, T - t₀) × (Ω ⊓ B)` for
`s ↦ valueL (w1p0CutoffRestrictL ... (uV (t₀ + s)))` whenever `uV` is `C¹` on `[t₀, T]` and
satisfies the weak PDE with continuous forcing `g` on `[t₀, T]`. -/
theorem isWeakDirichletHeatEvolution_cutoff_of_hasDerivAt {Ω B : Opens E} {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hΔM : ∀ x ∈ Ω, |Δ ψ x| ≤ M)
    (hts : tsupport ψ ⊆ (B : Set E))
    {t₀ T : ℝ} (ht₀T : t₀ < T)
    {uV uV' : ℝ → TauCeti.W1p0 volume Ω 2}
    {g : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (huV_cont : ContinuousOn uV (Icc t₀ T))
    (huV'_cont : ContinuousOn uV' (Icc t₀ T))
    (hg_cont : ContinuousOn g (Icc t₀ T))
    (hderiv : ∀ t ∈ Ioo t₀ T, HasDerivAt uV (uV' t) t)
    (hpde : ∀ t ∈ Ioo t₀ T, ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p0.valueL (uV' t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪g t, TauCeti.W1p0.valueL v⟫_ℝ) :
    IsWeakDirichletHeatEvolution (Ω ⊓ B) (T - t₀)
      (fun s ↦ cutoffForcingLp Ω B hψ hM hψM hgradM hΔM (g (t₀ + s)) (uV (t₀ + s)))
      (fun s ↦ TauCeti.W1p0.valueL
        (w1p0CutoffRestrictL 2 hψ hM hψM hgradM hts (uV (t₀ + s)))) := by
  have hshift_cont : ContinuousOn (fun s ↦ uV (t₀ + s)) (Icc 0 (T - t₀)) :=
    huV_cont.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hshift'_cont : ContinuousOn (fun s ↦ uV' (t₀ + s)) (Icc 0 (T - t₀)) :=
    huV'_cont.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hgshift_cont : ContinuousOn (fun s ↦ g (t₀ + s)) (Icc 0 (T - t₀)) :=
    hg_cont.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hK_cont : ContinuousOn
      (fun s ↦ w1p0CutoffRestrictL 2 hψ hM hψM hgradM hts (uV (t₀ + s))) (Icc 0 (T - t₀)) :=
    (w1p0CutoffRestrictL (Ω := Ω) (B := B) 2 hψ hM hψM hgradM hts).continuous.comp_continuousOn
      hshift_cont
  have hK'_cont : ContinuousOn
      (fun s ↦ w1p0CutoffRestrictL 2 hψ hM hψM hgradM hts (uV' (t₀ + s))) (Icc 0 (T - t₀)) :=
    (w1p0CutoffRestrictL (Ω := Ω) (B := B) 2 hψ hM hψM hgradM hts).continuous.comp_continuousOn
      hshift'_cont
  have hf_cont : ContinuousOn
      (fun s ↦ cutoffForcingLp Ω B hψ hM hψM hgradM hΔM (g (t₀ + s)) (uV (t₀ + s)))
      (Icc 0 (T - t₀)) :=
    (continuous_cutoffForcingLp Ω B hψ hM hψM hgradM hΔM).comp_continuousOn
      (hgshift_cont.prodMk hshift_cont)
  have hK_deriv : ∀ s ∈ Ioo 0 (T - t₀),
      HasDerivAt (fun τ ↦ w1p0CutoffRestrictL 2 hψ hM hψM hgradM hts (uV (t₀ + τ)))
        (w1p0CutoffRestrictL 2 hψ hM hψM hgradM hts (uV' (t₀ + s))) s := fun s hs ↦ by
    have hts' : t₀ + s ∈ Ioo t₀ T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcomp := (hasDerivAt_w1p0CutoffRestrictL_weak_pde hψ hM hψM hgradM hΔM hts
      (hderiv _ hts') (hpde _ hts')).1.scomp s ((hasDerivAt_id' s).const_add t₀)
    simpa only [Function.comp_def, one_smul] using hcomp
  refine isWeakDirichletHeatEvolution_of_hasDerivAt_w1p0 (sub_pos.mpr ht₀T) hK_cont hK_deriv
    (hK'_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2)
    (hf_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      have hts' : t₀ + s ∈ Ioo t₀ T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (hasDerivAt_w1p0CutoffRestrictL_weak_pde hψ hM hψM hgradM hΔM hts
        (hderiv _ hts') (hpde _ hts')).2)

end LocalizedPDE

end MeasureTheory

end
