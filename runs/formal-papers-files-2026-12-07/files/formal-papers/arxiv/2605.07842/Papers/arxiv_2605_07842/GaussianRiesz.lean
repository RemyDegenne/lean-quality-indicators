module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Baixiang Wu, Jun Xian, "Stable
   phase retrieval from short-time linear canonical transforms of signals in Gaussian
   shift-invariant spaces", arXiv:2605.07842, https://arxiv.org/abs/2605.07842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07842.DualShiftBounds

import TauCeti.Analysis.Fourier.LpSpace

/-!
# Riesz Bases and Canonical Dual Generators in Gaussian Shift-Invariant Spaces

This module establishes the optimal Gaussian and tensor-Gaussian Riesz basis bounds,
identification of the explicit dual generators `φ̃` and `φ̃_ξ` with `Gabor.dualGeneratorLp`,
and exact biorthogonality (Proposition 2.2, Eq. (9)) for `arXiv:2605.07842`.

## Main declarations

* `gaussianRieszLower`, `gaussianRieszUpper`, `periodizationPsi_gaussian_bounds`,
  `isRieszBasis_gaussianShift`
* `tensorGaussianRieszLower`, `tensorGaussianRieszUpper`,
  `periodizationPsi_tensorGaussian_bounds`, `isRieszBasis_tensorGaussianShift`
* `dualTensorGaussianLp_eq_dualGeneratorLp`, `dualGaussianLp_eq_dualGeneratorLp`
* `l2Inner_translate_dualTensorGaussian_eq_ite`, `l2Inner_translate_dualGaussian_eq_ite`

## Source correspondence

Corresponds to Section 2 (Subsection 2.3, Proposition 2.2, Eq. (8)–(11)) and Appendix A.1
(Lemma A.1) of `stlct_pr_arXiv.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2605_07842

/-! ### Optimal Riesz Bounds and `InnerProductSpace.IsRieszBasis` for Gaussian Shifts -/

/-- Optimal lower Riesz bound for `{φ(· - β n)}_{n ∈ ℤ}`:
`A_φ(σ, β) = √π σ ϑ₃(π / 2, exp(-β² / (4 σ²)))`. -/
def gaussianRieszLower (σ β : ℝ) : ℝ :=
  Real.sqrt Real.pi * σ *
    (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re

theorem gaussianRieszLower_def (σ β : ℝ) :
    gaussianRieszLower σ β =
      Real.sqrt Real.pi * σ *
        (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re :=
  by rfl

/-- Optimal upper Riesz bound for `{φ(· - β n)}_{n ∈ ℤ}`:
`B_φ(σ, β) = √π σ ϑ₃(0, exp(-β² / (4 σ²)))`. -/
def gaussianRieszUpper (σ β : ℝ) : ℝ :=
  Real.sqrt Real.pi * σ *
    (jacobiThetaThree 0 (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re

theorem gaussianRieszUpper_def (σ β : ℝ) :
    gaussianRieszUpper σ β =
      Real.sqrt Real.pi * σ *
        (jacobiThetaThree 0 (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re :=
  by rfl

/-- Strict positivity of `gaussianRieszLower σ β` for `σ > 0` and `β > 0`. -/
theorem gaussianRieszLower_pos {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    0 < gaussianRieszLower σ β := by
  have hc0 : 0 < Real.exp (-β ^ 2 / (4 * σ ^ 2)) := Real.exp_pos _
  have hc1 : Real.exp (-β ^ 2 / (4 * σ ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
  rw [gaussianRieszLower_def]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hσ)
    (jacobiThetaThree_re_pos (Real.pi / 2) hc0 hc1)

/-- Ordering `gaussianRieszLower σ β ≤ gaussianRieszUpper σ β` for `σ > 0` and `β > 0`. -/
theorem gaussianRieszLower_le_upper {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    gaussianRieszLower σ β ≤ gaussianRieszUpper σ β := by
  have hc0 : 0 < Real.exp (-β ^ 2 / (4 * σ ^ 2)) := Real.exp_pos _
  have hc1 : Real.exp (-β ^ 2 / (4 * σ ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
  rw [gaussianRieszLower_def, gaussianRieszUpper_def]
  exact mul_le_mul_of_nonneg_left (jacobiThetaThree_le_zero (Real.pi / 2) hc0 hc1) (by positivity)

/-- Pointwise periodization bounds `β A_φ ≤ Ψ_β(t) ≤ β B_φ` for the Gaussian generator. -/
theorem periodizationPsi_gaussian_bounds {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (t : ℝ) :
    β * gaussianRieszLower σ β ≤
        Gabor.periodizationPsi (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) β t ∧
      Gabor.periodizationPsi (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) β t ≤
        β * gaussianRieszUpper σ β := by
  have hc0 : 0 < Real.exp (-β ^ 2 / (4 * σ ^ 2)) := Real.exp_pos _
  have hc1 : Real.exp (-β ^ 2 / (4 * σ ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
  rw [periodizationPsi_gaussian hσ hβ t, gaussianRieszLower_def, gaussianRieszUpper_def]
  have hlo := jacobiThetaThree_pi_div_two_le (Real.pi * β * t) hc0 hc1
  have hhi := jacobiThetaThree_le_zero (Real.pi * β * t) hc0 hc1
  have hcoeff : 0 ≤ Real.sqrt Real.pi * σ * β := by positivity
  constructor
  · calc β * (Real.sqrt Real.pi * σ *
          (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re)
        = (Real.sqrt Real.pi * σ * β) *
          (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re := by
          ring
      _ ≤ (Real.sqrt Real.pi * σ * β) *
          (jacobiThetaThree ((Real.pi * β * t : ℝ) : ℂ) (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re :=
          mul_le_mul_of_nonneg_left hlo hcoeff
  · calc (Real.sqrt Real.pi * σ * β) *
          (jacobiThetaThree ((Real.pi * β * t : ℝ) : ℂ) (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re
        ≤ (Real.sqrt Real.pi * σ * β) *
          (jacobiThetaThree 0 (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re :=
          mul_le_mul_of_nonneg_left hhi hcoeff
      _ = β * (Real.sqrt Real.pi * σ *
          (jacobiThetaThree 0 (Real.exp (-β ^ 2 / (4 * σ ^ 2)))).re) := by ring

private lemma lpPeriodizationPsi_gaussian_ae_bounds {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    ∀ᵐ t ∂volume,
      β * gaussianRieszLower σ β ≤
        Gabor.lpPeriodizationPsi ((memLp_two_gaussianGen hσ).toLp _) β t ∧
      Gabor.lpPeriodizationPsi ((memLp_two_gaussianGen hσ).toLp _) β t ≤
        β * gaussianRieszUpper σ β := by
  filter_upwards [Gabor.lpPeriodizationPsi_ae_eq_periodizationPsi (integrable_gaussianGen hσ)
    (memLp_two_gaussianGen hσ) β] with t ht
  rw [ht]
  exact periodizationPsi_gaussian_bounds hσ hβ t

/-- **Riesz basis theorem for Gaussian shifts**: for `σ > 0` and `β > 0`, `{T_{β n} φ}_{n ∈ ℤ}`
forms a Riesz basis for `V_β^2(φ)` with bounds `(gaussianRieszLower σ β, gaussianRieszUpper σ β)`.
-/
theorem isRieszBasis_gaussianShift {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    InnerProductSpace.IsRieszBasis ℂ
      (Gabor.shiftBasisLp β ((memLp_two_gaussianGen hσ).toLp _))
      (gaussianRieszLower σ β) (gaussianRieszUpper σ β) :=
  Gabor.isRieszBasis_shiftBasisLp_of_periodization_bounds hβ
    (gaussianRieszLower_pos hσ hβ) (gaussianRieszLower_le_upper hσ hβ)
    (lpPeriodizationPsi_gaussian_ae_bounds hσ hβ)

/-- Optimal lower Riesz bound for `{φ_ξ(· - (β/2) n)}_{n ∈ ℤ}`:
`A_ξ(σ, β, ξ) = (σ √π / √2) exp(-ξ² / (2 σ²)) ϑ₃(π / 2, exp(-β² / (8 σ²)))`. -/
def tensorGaussianRieszLower (σ β ξ : ℝ) : ℝ :=
  (σ * Real.sqrt Real.pi / Real.sqrt 2) * Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) *
    (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re

theorem tensorGaussianRieszLower_def (σ β ξ : ℝ) :
    tensorGaussianRieszLower σ β ξ =
      (σ * Real.sqrt Real.pi / Real.sqrt 2) * Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) *
        (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re :=
  by rfl

/-- Optimal upper Riesz bound for `{φ_ξ(· - (β/2) n)}_{n ∈ ℤ}`:
`B_ξ(σ, β, ξ) = (σ √π / √2) exp(-ξ² / (2 σ²)) ϑ₃(0, exp(-β² / (8 σ²)))`. -/
def tensorGaussianRieszUpper (σ β ξ : ℝ) : ℝ :=
  (σ * Real.sqrt Real.pi / Real.sqrt 2) * Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) *
    (jacobiThetaThree 0 (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re

theorem tensorGaussianRieszUpper_def (σ β ξ : ℝ) :
    tensorGaussianRieszUpper σ β ξ =
      (σ * Real.sqrt Real.pi / Real.sqrt 2) * Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) *
        (jacobiThetaThree 0 (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re :=
  by rfl

/-- Strict positivity of `tensorGaussianRieszLower σ β ξ` for `σ > 0`, `β > 0`, and `ξ : ℝ`. -/
theorem tensorGaussianRieszLower_pos {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ξ : ℝ) :
    0 < tensorGaussianRieszLower σ β ξ := by
  have hc0 : 0 < Real.exp (-β ^ 2 / (8 * σ ^ 2)) := Real.exp_pos _
  have hc1 : Real.exp (-β ^ 2 / (8 * σ ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
  rw [tensorGaussianRieszLower_def]
  exact mul_pos (mul_pos (by positivity) (Real.exp_pos _))
    (jacobiThetaThree_re_pos (Real.pi / 2) hc0 hc1)

/-- Ordering `tensorGaussianRieszLower σ β ξ ≤ tensorGaussianRieszUpper σ β ξ`. -/
theorem tensorGaussianRieszLower_le_upper {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ξ : ℝ) :
    tensorGaussianRieszLower σ β ξ ≤ tensorGaussianRieszUpper σ β ξ := by
  have hc0 : 0 < Real.exp (-β ^ 2 / (8 * σ ^ 2)) := Real.exp_pos _
  have hc1 : Real.exp (-β ^ 2 / (8 * σ ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
  rw [tensorGaussianRieszLower_def, tensorGaussianRieszUpper_def]
  exact mul_le_mul_of_nonneg_left (jacobiThetaThree_le_zero (Real.pi / 2) hc0 hc1) (by positivity)

/-- Pointwise periodization bounds `(β / 2) A_ξ ≤ Ψ_{β/2}(t) ≤ (β / 2) B_ξ` for `φ_ξ`. -/
theorem periodizationPsi_tensorGaussian_bounds {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ξ t : ℝ) :
    (β / 2) * tensorGaussianRieszLower σ β ξ ≤
        Gabor.periodizationPsi (tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ) (β / 2) t ∧
      Gabor.periodizationPsi (tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ) (β / 2) t ≤
        (β / 2) * tensorGaussianRieszUpper σ β ξ := by
  have hc0 : 0 < Real.exp (-β ^ 2 / (8 * σ ^ 2)) := Real.exp_pos _
  have hc1 : Real.exp (-β ^ 2 / (8 * σ ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
  rw [periodizationPsi_tensorGaussian hσ hβ ξ t, tensorGaussianRieszLower_def,
    tensorGaussianRieszUpper_def]
  have hlo := jacobiThetaThree_pi_div_two_le (Real.pi * β * t / 2) hc0 hc1
  have hhi := jacobiThetaThree_le_zero (Real.pi * β * t / 2) hc0 hc1
  have hcoeff : 0 ≤ (σ * β * Real.sqrt Real.pi / (2 * Real.sqrt 2)) *
      Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) := by positivity
  have hfac1 :
      (β / 2) * ((σ * Real.sqrt Real.pi / Real.sqrt 2) * Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) *
        (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re) =
        (σ * β * Real.sqrt Real.pi / (2 * Real.sqrt 2)) * Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) *
          (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re := by
    ring
  have hfac2 :
      (β / 2) * ((σ * Real.sqrt Real.pi / Real.sqrt 2) * Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) *
        (jacobiThetaThree 0 (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re) =
        (σ * β * Real.sqrt Real.pi / (2 * Real.sqrt 2)) * Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) *
          (jacobiThetaThree 0 (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re := by
    ring
  rw [hfac1, hfac2]
  exact ⟨mul_le_mul_of_nonneg_left hlo hcoeff, mul_le_mul_of_nonneg_left hhi hcoeff⟩

private lemma lpPeriodizationPsi_tensorGaussian_ae_bounds {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (ξ : ℝ) :
    ∀ᵐ t ∂volume,
      (β / 2) * tensorGaussianRieszLower σ β ξ ≤
        Gabor.lpPeriodizationPsi ((memLp_two_tensorGaussian hσ ξ).toLp _) (β / 2) t ∧
      Gabor.lpPeriodizationPsi ((memLp_two_tensorGaussian hσ ξ).toLp _) (β / 2) t ≤
        (β / 2) * tensorGaussianRieszUpper σ β ξ := by
  filter_upwards [Gabor.lpPeriodizationPsi_ae_eq_periodizationPsi (integrable_tensorGaussian hσ ξ)
    (memLp_two_tensorGaussian hσ ξ) (β / 2)] with t ht
  rw [ht]
  exact periodizationPsi_tensorGaussian_bounds hσ hβ ξ t

/-- **Riesz basis theorem for tensor-Gaussian shifts**: for `σ > 0`, `β > 0`, and `ξ : ℝ`,
`{T_{(β/2) n} φ_ξ}_{n ∈ ℤ}` forms a Riesz basis for `V_{β/2}^2(φ_ξ)` with bounds
`(tensorGaussianRieszLower σ β ξ, tensorGaussianRieszUpper σ β ξ)`. -/
theorem isRieszBasis_tensorGaussianShift {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ξ : ℝ) :
    InnerProductSpace.IsRieszBasis ℂ
      (Gabor.shiftBasisLp (β / 2) ((memLp_two_tensorGaussian hσ ξ).toLp _))
      (tensorGaussianRieszLower σ β ξ) (tensorGaussianRieszUpper σ β ξ) :=
  Gabor.isRieszBasis_shiftBasisLp_of_periodization_bounds (half_pos hβ)
    (tensorGaussianRieszLower_pos hσ hβ ξ) (tensorGaussianRieszLower_le_upper hσ hβ ξ)
    (lpPeriodizationPsi_tensorGaussian_ae_bounds hσ hβ ξ)

/-! ### Identification with `Gabor.dualGeneratorLp` and Exact Biorthogonality (Prop. 2.2) -/

/-- The `L²` class of the explicit dual generator `dualTensorGaussian σ β ξ` coincides with
`Gabor.dualGeneratorLp (β / 2) ((memLp_two_tensorGaussian hσ ξ).toLp _)`. -/
theorem dualTensorGaussianLp_eq_dualGeneratorLp {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ξ : ℝ) :
    (memLp_two_dualTensorGaussian hσ hβ ξ).toLp (dualTensorGaussian σ β ξ) =
      Gabor.dualGeneratorLp (β / 2) ((memLp_two_tensorGaussian hσ ξ).toLp _) := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [Lp.ext_iff]
  have hae_ft1 := (integrable_dualTensorGaussian hσ hβ ξ).coeFn_fourier_toLp
    (memLp_two_dualTensorGaussian hσ hβ ξ)
  have hae_ft2 := Gabor.fourierTransform_dualGeneratorLp_ae_eq_dualMultiplier
    (integrable_tensorGaussian hσ ξ) (memLp_two_tensorGaussian hσ ξ) (half_pos hβ)
    (tensorGaussianRieszLower_pos hσ hβ ξ)
    (Eventually.of_forall fun t ↦ (periodizationPsi_tensorGaussian_bounds hσ hβ ξ t).1)
  filter_upwards [hae_ft1, hae_ft2] with γ h1 h2
  change ((𝓕 ((memLp_two_dualTensorGaussian hσ hβ ξ).toLp
    (dualTensorGaussian σ β ξ)) : Lp ℂ 2 volume) : ℝ → ℂ) γ = _
  rw [h1, h2, fourier_dualTensorGaussian hσ hβ ξ γ]

/-- The `L²` class of the explicit dual generator `dualGaussian σ β` coincides with
`Gabor.dualGeneratorLp β ((memLp_two_gaussianGen hσ).toLp _)`. -/
theorem dualGaussianLp_eq_dualGeneratorLp {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    (memLp_two_dualGaussian hσ hβ).toLp (dualGaussian σ β) =
      Gabor.dualGeneratorLp β ((memLp_two_gaussianGen hσ).toLp _) := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [Lp.ext_iff]
  have hae_ft1 := (integrable_dualGaussian hσ hβ).coeFn_fourier_toLp
    (memLp_two_dualGaussian hσ hβ)
  have hae_ft2 := Gabor.fourierTransform_dualGeneratorLp_ae_eq_dualMultiplier
    (integrable_gaussianGen hσ) (memLp_two_gaussianGen hσ) hβ
    (gaussianRieszLower_pos hσ hβ)
    (Eventually.of_forall fun t ↦ (periodizationPsi_gaussian_bounds hσ hβ t).1)
  filter_upwards [hae_ft1, hae_ft2] with γ h1 h2
  change ((𝓕 ((memLp_two_dualGaussian hσ hβ).toLp
    (dualGaussian σ β)) : Lp ℂ 2 volume) : ℝ → ℂ) γ = _
  rw [h1, h2, fourier_dualGaussian hσ hβ γ]

/-- **Exact biorthogonality** of `{T_{(β/2) j} φ_ξ}_{j ∈ ℤ}` and `{T_{(β/2) k} φ̃_ξ}_{k ∈ ℤ}`
(Proposition 2.2 / Eq. (9)):
`l2Inner (T_{(β/2) j} φ_ξ) (T_{(β/2) k} φ̃_ξ) = if j = k then 1 else 0`. -/
theorem l2Inner_translate_dualTensorGaussian_eq_ite {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ξ : ℝ)
    (j k : ℤ) :
    l2Inner (fun t : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (t - (β / 2) * j))
        (fun t : ℝ ↦ dualTensorGaussian σ β ξ (t - (β / 2) * k)) =
      if j = k then 1 else 0 := by
  let φξ : ℝ → ℂ := tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ
  let φξt : ℝ → ℂ := dualTensorGaussian σ β ξ
  have hu2 : MemLp (fun t : ℝ ↦ φξ (t - (β / 2) * j)) 2 volume :=
    (memLp_two_tensorGaussian hσ ξ).comp_measurePreserving
      (measurePreserving_sub_right volume ((β / 2) * j))
  have hv2 : MemLp (fun t : ℝ ↦ φξt (t - (β / 2) * k)) 2 volume :=
    (memLp_two_dualTensorGaussian hσ hβ ξ).comp_measurePreserving
      (measurePreserving_sub_right volume ((β / 2) * k))
  have htr_u : hu2.toLp (fun t : ℝ ↦ φξ (t - (β / 2) * j)) =
      Gabor.translateLp ((β / 2) * j) ((memLp_two_tensorGaussian hσ ξ).toLp φξ) := by
    rw [Lp.ext_iff]
    filter_upwards [hu2.coeFn_toLp,
      Gabor.coeFn_translateLp ((β / 2) * j) ((memLp_two_tensorGaussian hσ ξ).toLp φξ),
      (measurePreserving_sub_right volume ((β / 2) * j)).quasiMeasurePreserving.ae
        (memLp_two_tensorGaussian hσ ξ).coeFn_toLp] with t h1 h2 h3
    rw [h1, h2, Gabor.translateFun_apply, h3]
  have htr_v : hv2.toLp (fun t : ℝ ↦ φξt (t - (β / 2) * k)) =
      Gabor.translateLp ((β / 2) * k)
        (Gabor.dualGeneratorLp (β / 2) ((memLp_two_tensorGaussian hσ ξ).toLp φξ)) := by
    rw [← dualTensorGaussianLp_eq_dualGeneratorLp hσ hβ ξ, Lp.ext_iff]
    filter_upwards [hv2.coeFn_toLp,
      Gabor.coeFn_translateLp ((β / 2) * k) ((memLp_two_dualTensorGaussian hσ hβ ξ).toLp φξt),
      (measurePreserving_sub_right volume ((β / 2) * k)).quasiMeasurePreserving.ae
        (memLp_two_dualTensorGaussian hσ hβ ξ).coeFn_toLp] with t h1 h2 h3
    rw [h1, h2, Gabor.translateFun_apply, h3]
  rw [l2Inner_eq_lp_inner hu2 hv2, htr_u, htr_v, ← inner_conj_symm,
    Gabor.inner_translateLp_dualGeneratorLp_eq_ite (half_pos hβ)
      (tensorGaussianRieszLower_pos hσ hβ ξ) (tensorGaussianRieszLower_le_upper hσ hβ ξ)
      (lpPeriodizationPsi_tensorGaussian_ae_bounds hσ hβ ξ) j k]
  split_ifs <;> simp

/-- **Exact biorthogonality** of `{T_{β j} φ}_{j ∈ ℤ}` and `{T_{β k} φ̃}_{k ∈ ℤ}`
(Proposition 2.2):
`l2Inner (T_{β j} φ) (T_{β k} φ̃) = if j = k then 1 else 0`. -/
theorem l2Inner_translate_dualGaussian_eq_ite {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (j k : ℤ) :
    l2Inner (fun t : ℝ ↦ (gaussianGen σ (t - β * j) : ℂ))
        (fun t : ℝ ↦ dualGaussian σ β (t - β * k)) =
      if j = k then 1 else 0 := by
  have h := l2Inner_translate_dualTensorGaussian_eq_ite
    (by positivity : 0 < Real.sqrt 2 * σ) (by positivity : 0 < 2 * β) 0 j k
  have hgen (n : ℤ) :
      (fun t : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen (Real.sqrt 2 * σ) s : ℂ)) 0
        (t - ((2 * β) / 2) * n)) =
      fun t : ℝ ↦ (gaussianGen σ (t - β * n) : ℂ) := by
    funext t
    rw [tensorProd_apply, Complex.star_def, Complex.conj_ofReal, gaussianGen_apply,
      gaussianGen_apply, gaussianGen_apply, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have harg : t - (2 * β) / 2 * (n : ℝ) - 0 = t - β * (n : ℝ) := by ring
    rw [harg]
    field_simp [hσ.ne']
    rw [hsq2]
    ring
  have hdual (n : ℤ) :
      (fun t : ℝ ↦ dualTensorGaussian (Real.sqrt 2 * σ) (2 * β) 0 (t - ((2 * β) / 2) * n)) =
      fun t : ℝ ↦ dualGaussian σ β (t - β * n) := by
    funext t
    rw [dualGaussian_apply, show (2 * β) / 2 = β by ring]
  rwa [hgen j, hdual k] at h

end Papers.arxiv_2605_07842
