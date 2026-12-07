/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

import PaperLib.Analysis.Fourier.HausdorffYoungLp
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Planar `W^{1,2}` Fourier–Plancherel Identities and `L^q` Embeddings

Reusable whole-space `W^{1,2}(E)` Fourier analysis on a finite-dimensional real
inner product space `E`, culminating in the two-dimensional `W^{1,2}(E) ↪ L^q(E)` (`2 ≤ q < ∞`)
Sobolev embedding with explicit quantitative `L³` constant via Hausdorff–Young and Hölder
interpolation:

1. **Complexification and `L²` Fourier transform (`W1p.complexValue`, `W1p.fourierValue`)**:
   casts `W1p.value u` from `volume.restrict ⊤` to `volume`, complexifies via `Complex.ofRealCLM`,
   and applies Mathlib's unitary `L²` Fourier transform `𝓕`.
2. **Sobolev–Plancherel identities**:
   identifies `∫ ξ, ‖fourierValue u ξ‖² = ‖W1p.value u‖²`,
   `∫ ξ, (2π ‖ξ‖)² ‖fourierValue u ξ‖² = ‖W1p.gradient u‖²`, and
   `∫ ξ, (1 + (2π)² ‖ξ‖²) ‖fourierValue u ξ‖² = ‖u‖²`.
3. **Two-dimensional Japanese-bracket integrals and `L^q` / `L³` embeddings**:
   for `Module.finrank ℝ E = 2` and `2 < r`, evaluates
   `∫ ξ, (1 + (2π)² ‖ξ‖²) ^ (-r / 2) = 1 / (2π (r - 2))` (in particular `1 / (8π)` at `r = 6`),
   and deduces `W^{1,2}(E) ↪ L^q(E)` for `2 ≤ q < ∞` and the explicit `L³` bound
   `‖u‖_{L³} ≤ (8π)^{-1/6} ‖u‖_{W^{1,2}}` (and `‖u‖_{L³}³ ≤ √(π / 2) ‖u‖_{W^{1,2}}³`).
4. **Non-vacuity and sharpness witnesses** on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `TauCeti.W1p.complexValue`, `TauCeti.W1p.complexValue_def`, `TauCeti.W1p.complexValue_ae`,
  `TauCeti.W1p.norm_complexValue`.
* `TauCeti.W1p.fourierValue`, `TauCeti.W1p.fourierValue_def`, `TauCeti.W1p.norm_fourierValue`.
* `TauCeti.W1p.integral_norm_sq_fourierValue`,
  `TauCeti.W1p.integrable_norm_sq_mul_norm_fourierValue`,
  `TauCeti.W1p.integral_norm_sq_mul_norm_fourierValue`,
  `TauCeti.W1p.integrable_one_add_two_pi_sq_norm_sq_mul_norm_fourierValue_sq`,
  `TauCeti.W1p.integral_one_add_two_pi_sq_norm_sq_mul_norm_fourierValue_sq`.
* `TauCeti.W1p.integrable_one_add_two_pi_sq_norm_sq_rpow`,
  `TauCeti.W1p.integral_one_add_two_pi_sq_norm_sq_rpow_of_finrank_two`,
  `TauCeti.W1p.integral_one_add_two_pi_sq_norm_sq_rpow_neg_three`.
* `TauCeti.W1p.memLp_value_of_two_le`, `TauCeti.W1p.eLpNorm_value_le_of_two_le`,
  `TauCeti.W1p.norm_toLp_value_le_of_two_le`.
* `TauCeti.W1p.memLp_three_value`, `TauCeti.W1p.eLpNorm_three_value_le`,
  `TauCeti.W1p.norm_three_toLp_value_le`,
  `TauCeti.W1p.norm_three_toLp_value_cube_le_sqrt_pi_div_two`.
* `TauCeti.W1p.exists_nonzero_w12_planar`, `TauCeti.W1p.not_exists_w12_value_ae_eq_one`,
  `TauCeti.W1p.exists_memLp_two_not_memLp_three`.
-/

public section

noncomputable section

open MeasureTheory Module TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace LineDeriv NNReal Real SchwartzMap

open TauCeti

namespace TauCeti.W1p

section ComplexAndFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma restrict_top_volume :
    (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
  simp

/-- Complexified `L²(E)` value representative of a whole-space Sobolev function
`u ∈ W^{1,2}(E)`, obtained by casting from `volume.restrict ⊤` to `volume` and composing with
`Complex.ofRealCLM`. -/
@[expose]
def complexValue (u : W1p (volume : Measure E) ⊤ 2) : Lp ℂ 2 (volume : Measure E) :=
  Complex.ofRealCLM.compLp
    (castLpₗᵢ (𝕜 := ℝ) (by simp only [Opens.coe_top, Measure.restrict_univ]) (W1p.value u))

/-- Definitional formula for `TauCeti.W1p.complexValue`. -/
theorem complexValue_def (u : W1p (volume : Measure E) ⊤ 2) :
    W1p.complexValue u =
      Complex.ofRealCLM.compLp
        (castLpₗᵢ (𝕜 := ℝ) (by simp only [Opens.coe_top, Measure.restrict_univ]) (W1p.value u)) :=
  rfl

/-- Almost everywhere on `E`, `W1p.complexValue u` equals the complexified `W1p.value u`. -/
theorem complexValue_ae (u : W1p (volume : Measure E) ⊤ 2) :
    (W1p.complexValue u : E → ℂ) =ᵐ[volume] fun x ↦ (W1p.value u x : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp
    (castLpₗᵢ (𝕜 := ℝ) (by simp only [Opens.coe_top, Measure.restrict_univ])
      (W1p.value u))] with x hx
  rw [W1p.complexValue_def, hx, Complex.ofRealCLM_apply,
    coeFn_castLpₗᵢ (by simp only [Opens.coe_top, Measure.restrict_univ]) (W1p.value u) x]

@[simp]
theorem complexValue_zero :
    W1p.complexValue (0 : W1p (volume : Measure E) ⊤ 2) = 0 := by
  rw [W1p.complexValue_def, ← W1p.valueL_apply, map_zero, map_zero]
  exact map_zero (Complex.ofRealCLM.compLpₗ 2 (volume : Measure E))

@[simp]
theorem complexValue_add (u v : W1p (volume : Measure E) ⊤ 2) :
    W1p.complexValue (u + v) = W1p.complexValue u + W1p.complexValue v := by
  rw [W1p.complexValue_def, W1p.complexValue_def, W1p.complexValue_def, ← W1p.valueL_apply,
    map_add, map_add, W1p.valueL_apply, W1p.valueL_apply]
  exact map_add (Complex.ofRealCLM.compLpₗ 2 (volume : Measure E)) _ _

@[simp]
theorem complexValue_neg (u : W1p (volume : Measure E) ⊤ 2) :
    W1p.complexValue (-u) = -W1p.complexValue u := by
  rw [W1p.complexValue_def, W1p.complexValue_def, ← W1p.valueL_apply, map_neg, map_neg,
    W1p.valueL_apply]
  exact map_neg (Complex.ofRealCLM.compLpₗ 2 (volume : Measure E)) _

@[simp]
theorem complexValue_sub (u v : W1p (volume : Measure E) ⊤ 2) :
    W1p.complexValue (u - v) = W1p.complexValue u - W1p.complexValue v := by
  rw [sub_eq_add_neg, W1p.complexValue_add, W1p.complexValue_neg, ← sub_eq_add_neg]

@[simp]
theorem complexValue_smul (c : ℝ) (u : W1p (volume : Measure E) ⊤ 2) :
    W1p.complexValue (c • u) = c • W1p.complexValue u := by
  rw [W1p.complexValue_def, W1p.complexValue_def, ← W1p.valueL_apply, map_smul, map_smul,
    W1p.valueL_apply]
  exact map_smul (Complex.ofRealCLM.compLpₗ 2 (volume : Measure E)) c _

/-- Complexifying `W1p.value u` preserves the `L²` norm: `‖complexValue u‖ = ‖W1p.value u‖`. -/
@[simp]
theorem norm_complexValue (u : W1p (volume : Measure E) ⊤ 2) :
    ‖W1p.complexValue u‖ = ‖W1p.value u‖ := by
  let v := castLpₗᵢ (𝕜 := ℝ) restrict_top_volume (W1p.value u)
  have hv : ‖v‖ = ‖W1p.value u‖ :=
    (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume).norm_map (W1p.value u)
  rw [← hv, W1p.complexValue_def, Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp v] with x hx
  rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]

/-- `W1p.complexValue` is injective on `W1p (volume : Measure E) ⊤ 2`. -/
theorem complexValue_injective :
    Function.Injective (W1p.complexValue (E := E)) := fun u v h ↦ by
  apply W1p.ext_value
  refine Lp.ext (Filter.EventuallyEq.filter_mono ?_ (ae_mono Measure.restrict_le_self))
  filter_upwards [W1p.complexValue_ae u, W1p.complexValue_ae v] with x hu hv
  have hEq : (W1p.complexValue u : E → ℂ) x = (W1p.complexValue v : E → ℂ) x := by rw [h]
  rw [hu, hv] at hEq
  exact Complex.ofReal_injective hEq

/-- The `L²(E)` Fourier transform `𝓕 (complexValue u)` of a whole-space Sobolev function
`u ∈ W^{1,2}(E)`. -/
@[expose]
def fourierValue (u : W1p (volume : Measure E) ⊤ 2) : Lp ℂ 2 (volume : Measure E) :=
  𝓕 (W1p.complexValue u)

/-- Definitional formula for `TauCeti.W1p.fourierValue`. -/
theorem fourierValue_def (u : W1p (volume : Measure E) ⊤ 2) :
    W1p.fourierValue u = 𝓕 (W1p.complexValue u) :=
  rfl

@[simp]
theorem fourierValue_zero :
    W1p.fourierValue (0 : W1p (volume : Measure E) ⊤ 2) = 0 := by
  rw [W1p.fourierValue_def, W1p.complexValue_zero, FourierTransform.fourier_zero]

@[simp]
theorem fourierValue_add (u v : W1p (volume : Measure E) ⊤ 2) :
    W1p.fourierValue (u + v) = W1p.fourierValue u + W1p.fourierValue v := by
  rw [W1p.fourierValue_def, W1p.complexValue_add, FourierTransform.fourier_add]
  rfl

@[simp]
theorem fourierValue_neg (u : W1p (volume : Measure E) ⊤ 2) :
    W1p.fourierValue (-u) = -W1p.fourierValue u := by
  rw [W1p.fourierValue_def, W1p.complexValue_neg, FourierTransform.fourier_neg]
  rfl

@[simp]
theorem fourierValue_sub (u v : W1p (volume : Measure E) ⊤ 2) :
    W1p.fourierValue (u - v) = W1p.fourierValue u - W1p.fourierValue v := by
  rw [sub_eq_add_neg, W1p.fourierValue_add, W1p.fourierValue_neg, ← sub_eq_add_neg]

@[simp]
theorem fourierValue_smul (c : ℝ) (u : W1p (volume : Measure E) ⊤ 2) :
    W1p.fourierValue (c • u) = c • W1p.fourierValue u := by
  rw [W1p.fourierValue_def, W1p.complexValue_smul]
  exact (Lp.fourierTransformₗᵢ E ℂ).map_smul_of_tower c (W1p.complexValue u)

/-- Plancherel isometry for `W1p.fourierValue`: `‖fourierValue u‖ = ‖W1p.value u‖`. -/
@[simp]
theorem norm_fourierValue (u : W1p (volume : Measure E) ⊤ 2) :
    ‖W1p.fourierValue u‖ = ‖W1p.value u‖ := by
  rw [W1p.fourierValue_def, Lp.norm_fourier_eq, W1p.norm_complexValue]

/-- `W1p.fourierValue` is injective on `W1p (volume : Measure E) ⊤ 2`. -/
theorem fourierValue_injective :
    Function.Injective (W1p.fourierValue (E := E)) := fun _ _ h ↦
  W1p.complexValue_injective ((Lp.fourierTransformₗᵢ E ℂ).injective h)

/-! ### Sobolev–Plancherel identities -/

/-- Plancherel identity for the value of `u ∈ W^{1,2}(E)`:
`∫ ξ, ‖fourierValue u ξ‖ ^ 2 = ‖W1p.value u‖ ^ 2`. -/
theorem integral_norm_sq_fourierValue (u : W1p (volume : Measure E) ⊤ 2) :
    ∫ ξ : E, ‖W1p.fourierValue u ξ‖ ^ 2 = ‖W1p.value u‖ ^ 2 := by
  rw [Lp.integral_norm_sq_eq_norm_sq (W1p.fourierValue u), W1p.norm_fourierValue]

private lemma locallyIntegrable_continuous_mul_lp {f : Lp ℂ 2 (volume : Measure E)}
    {c : E → ℂ} (hc : Continuous c) :
    LocallyIntegrable (fun ξ : E ↦ c ξ * f ξ) volume := by
  have hf : LocallyIntegrable (f : E → ℂ) volume :=
    (Lp.memLp f).locallyIntegrable one_le_two
  intro x
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
  obtain ⟨M, hM⟩ := isCompact_closedBall x 1 |>.exists_bound_of_continuousOn hc.continuousOn
  refine ((hf.integrableOn_isCompact (isCompact_closedBall x 1)).norm.const_mul M).mono'
    (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM ξ hξ) (norm_nonneg _)

private lemma fourierValue_mul_inner_ae (u : W1p (volume : Measure E) ⊤ 2) (v : E) :
    ∀ᵐ ξ ∂(volume : Measure E),
      (2 * π * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * W1p.fourierValue u ξ =
        (𝓕 (Complex.ofRealCLM.compLp
          ((innerSL ℝ v).compLp (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume (W1p.gradient u)))) :
            Lp ℂ 2 (volume : Measure E)) ξ := by
  let uTop : Lp ℝ 2 (volume : Measure E) := castLpₗᵢ (𝕜 := ℝ) restrict_top_volume (W1p.value u)
  let gv : Lp ℝ 2 (volume : Measure E) :=
    (innerSL ℝ v).compLp (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume (W1p.gradient u))
  have hweak : HasWeakLineDerivOn volume ⊤ uTop gv v := by
    refine (((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn v).congr_ae ?_).congr_ae_deriv ?_
    · exact Filter.EventuallyEq.filter_mono
        (.of_forall fun x ↦ (coeFn_castLpₗᵢ restrict_top_volume (W1p.value u) x).symm)
        (ae_mono Measure.restrict_le_self)
    · refine Filter.EventuallyEq.filter_mono ?_ (ae_mono Measure.restrict_le_self)
      filter_upwards [(innerSL ℝ v).coeFn_compLp
        (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume (W1p.gradient u))] with x hx
      rw [hx, coeFn_castLpₗᵢ restrict_top_volume (W1p.gradient u) x, innerSL_apply_apply,
        innerSL_apply_apply, real_inner_comm]
  have hdist :
      ∂_{v} (Lp.toTemperedDistribution (W1p.complexValue u)) =
        Lp.toTemperedDistribution (Complex.ofRealCLM.compLp gv) :=
    (hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq uTop gv v).mp hweak
  have hfdist := congrArg (𝓕 ·) hdist
  rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
    Lp.fourier_toTemperedDistribution_eq] at hfdist
  let w : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp gv)
  have hg_loc : LocallyIntegrable
      (fun ξ : E ↦ (2 * π * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * W1p.fourierValue u ξ) volume :=
    locallyIntegrable_continuous_mul_lp (by fun_prop)
  have hae := Lp.ae_eq_of_toTemperedDistribution_apply_eq w hg_loc fun φ ↦ by
    have h1 := congrArg (fun T : 𝓢'(E, ℂ) ↦ T φ) hfdist.symm
    rw [smul_apply, smul_eq_mul] at h1
    have hinner_tg : (fun ξ : E ↦ (⟪ξ, v⟫_ℝ : ℂ)).HasTemperateGrowth := by fun_prop
    have hsmul :
        TemperedDistribution.smulLeftCLM ℂ (inner ℝ · v)
            ((W1p.fourierValue u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) φ =
          ∫ ξ : E, φ ξ * ((⟪ξ, v⟫_ℝ : ℂ) * W1p.fourierValue u ξ) := by
      simpa only [smul_eq_mul] using
        Lp.smulLeftCLM_toTemperedDistribution_apply (F := ℂ) hinner_tg (W1p.fourierValue u) φ
    have hpair :
        (2 * π * Complex.I) * ∫ ξ : E, φ ξ * ((⟪ξ, v⟫_ℝ : ℂ) * W1p.fourierValue u ξ) =
          ∫ ξ : E, φ ξ • ((2 * π * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * W1p.fourierValue u ξ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [smul_eq_mul]
      ring
    rw [← W1p.fourierValue_def] at h1
    rw [hsmul] at h1
    simpa only [w, smul_eq_mul] using h1.trans hpair
  exact hae.symm

private lemma integrable_norm_sq_mul_inner_sq (u : W1p (volume : Measure E) ⊤ 2) (v : E) :
    Integrable (fun ξ : E ↦ (2 * π) ^ 2 * ⟪ξ, v⟫_ℝ ^ 2 * ‖W1p.fourierValue u ξ‖ ^ 2) volume ∧
      ∫ ξ : E, (2 * π) ^ 2 * ⟪ξ, v⟫_ℝ ^ 2 * ‖W1p.fourierValue u ξ‖ ^ 2 =
        ∫ x : E, ⟪W1p.gradient u x, v⟫_ℝ ^ 2 := by
  let gv : Lp ℝ 2 (volume : Measure E) :=
    (innerSL ℝ v).compLp (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume (W1p.gradient u))
  let gvC : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp gv
  let w : Lp ℂ 2 (volume : Measure E) := 𝓕 gvC
  have hae : (fun ξ : E ↦ (2 * π) ^ 2 * ⟪ξ, v⟫_ℝ ^ 2 * ‖W1p.fourierValue u ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : E ↦ ‖w ξ‖ ^ 2 := by
    filter_upwards [fourierValue_mul_inner_ae u v] with ξ hξ
    rw [← hξ, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one, mul_pow, mul_pow, mul_pow, sq_abs]
    ring
  have hint_w : Integrable (fun ξ : E ↦ ‖w ξ‖ ^ 2) volume :=
    (Lp.memLp w).norm.integrable_sq
  have hint : Integrable
      (fun ξ : E ↦ (2 * π) ^ 2 * ⟪ξ, v⟫_ℝ ^ 2 * ‖W1p.fourierValue u ξ‖ ^ 2) volume :=
    hint_w.congr hae.symm
  have hnorm_gvC : ‖gvC‖ = ‖gv‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp gv] with x hx
    rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
  have hgv_ae : (fun x : E ↦ ‖gv x‖ ^ 2) =ᵐ[volume] fun x : E ↦ ⟪W1p.gradient u x, v⟫_ℝ ^ 2 := by
    filter_upwards [(innerSL ℝ v).coeFn_compLp
      (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume (W1p.gradient u))] with x hx
    rw [hx, coeFn_castLpₗᵢ restrict_top_volume (W1p.gradient u) x, innerSL_apply_apply,
      real_inner_comm, Real.norm_eq_abs, sq_abs]
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae hae, Lp.integral_norm_sq_eq_norm_sq w, Lp.norm_fourier_eq gvC,
    hnorm_gvC, ← Lp.integral_norm_sq_eq_norm_sq gv, integral_congr_ae hgv_ae]

/-- Integrability of the Fourier kinetic weight `(2 * π * ‖ξ‖) ^ 2 * ‖fourierValue u ξ‖ ^ 2`
for `u ∈ W^{1,2}(E)`. -/
theorem integrable_norm_sq_mul_norm_fourierValue (u : W1p (volume : Measure E) ⊤ 2) :
    Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ 2 * ‖W1p.fourierValue u ξ‖ ^ 2) volume := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ 2 * ‖W1p.fourierValue u ξ‖ ^ 2) =
      fun ξ ↦ ∑ i, (2 * π) ^ 2 * ⟪ξ, b i⟫_ℝ ^ 2 * ‖W1p.fourierValue u ξ‖ ^ 2 := by
    ext ξ
    rw [← Finset.sum_mul, ← Finset.mul_sum, b.sum_sq_inner_left, mul_pow]
  rw [hsum]
  exact integrable_finsetSum _ fun i _ ↦ (integrable_norm_sq_mul_inner_sq u (b i)).1

/-- **Sobolev–Plancherel gradient identity**: for `u ∈ W^{1,2}(E)`,
`∫ ξ, (2 * π * ‖ξ‖) ^ 2 * ‖fourierValue u ξ‖ ^ 2 = ‖W1p.gradient u‖ ^ 2`. -/
theorem integral_norm_sq_mul_norm_fourierValue (u : W1p (volume : Measure E) ⊤ 2) :
    ∫ ξ : E, (2 * π * ‖ξ‖) ^ 2 * ‖W1p.fourierValue u ξ‖ ^ 2 = ‖W1p.gradient u‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  have hsum_f : (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ 2 * ‖W1p.fourierValue u ξ‖ ^ 2) =
      fun ξ ↦ ∑ i, (2 * π) ^ 2 * ⟪ξ, b i⟫_ℝ ^ 2 * ‖W1p.fourierValue u ξ‖ ^ 2 := by
    ext ξ
    rw [← Finset.sum_mul, ← Finset.mul_sum, b.sum_sq_inner_left, mul_pow]
  have hint_g (i : Fin (finrank ℝ E)) :
      Integrable (fun x : E ↦ ⟪W1p.gradient u x, b i⟫_ℝ ^ 2) volume := by
    refine ((((Lp.memLp (W1p.gradient u)).norm.integrable_sq).mono_measure
        (by rw [restrict_top_volume])).mono' ?_ (.of_forall fun x ↦ ?_))
    · exact (((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
        (by rw [restrict_top_volume])).inner aestronglyMeasurable_const).pow 2
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm (W1p.gradient u x) (b i)).trans
          (by rw [b.norm_eq_one i, mul_one])) 2
  have hgrad_int : ∫ x : E, ‖W1p.gradient u x‖ ^ 2 = ‖W1p.gradient u‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u]
    change ∫ x : E, ‖W1p.gradient u x‖ ^ 2 = ∫ x in Set.univ, ‖W1p.gradient u x‖ ^ 2
    exact setIntegral_univ.symm
  rw [hsum_f, integral_finsetSum _ fun i _ ↦ (integrable_norm_sq_mul_inner_sq u (b i)).1]
  simp_rw [(integrable_norm_sq_mul_inner_sq u (b _)).2]
  rw [← integral_finsetSum _ fun i _ ↦ hint_g i, ← hgrad_int]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  exact b.sum_sq_inner_left (W1p.gradient u x)

/-- Integrability of `(1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * ‖fourierValue u ξ‖ ^ 2` for
`u ∈ W^{1,2}(E)`. -/
theorem integrable_one_add_two_pi_sq_norm_sq_mul_norm_fourierValue_sq
    (u : W1p (volume : Measure E) ⊤ 2) :
    Integrable (fun ξ : E ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * ‖W1p.fourierValue u ξ‖ ^ 2) volume := by
  have heq : (fun ξ : E ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * ‖W1p.fourierValue u ξ‖ ^ 2) =
      fun ξ ↦ ‖W1p.fourierValue u ξ‖ ^ 2 + (2 * π * ‖ξ‖) ^ 2 * ‖W1p.fourierValue u ξ‖ ^ 2 := by
    ext ξ; rw [mul_pow]; ring
  rw [heq]
  exact ((Lp.memLp (W1p.fourierValue u)).norm.integrable_sq).add
    (W1p.integrable_norm_sq_mul_norm_fourierValue u)

/-- **Full Sobolev–Plancherel identity** for `u ∈ W^{1,2}(E)`:
`∫ ξ, (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * ‖fourierValue u ξ‖ ^ 2 = ‖u‖ ^ 2`. -/
theorem integral_one_add_two_pi_sq_norm_sq_mul_norm_fourierValue_sq
    (u : W1p (volume : Measure E) ⊤ 2) :
    ∫ ξ : E, (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * ‖W1p.fourierValue u ξ‖ ^ 2 = ‖u‖ ^ 2 := by
  have heq : (fun ξ : E ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * ‖W1p.fourierValue u ξ‖ ^ 2) =
      fun ξ ↦ ‖W1p.fourierValue u ξ‖ ^ 2 + (2 * π * ‖ξ‖) ^ 2 * ‖W1p.fourierValue u ξ‖ ^ 2 := by
    ext ξ; rw [mul_pow]; ring
  rw [heq, integral_add ((Lp.memLp (W1p.fourierValue u)).norm.integrable_sq)
      (W1p.integrable_norm_sq_mul_norm_fourierValue u),
    W1p.integral_norm_sq_fourierValue u, W1p.integral_norm_sq_mul_norm_fourierValue u,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]

end ComplexAndFourier

/-! ### Scaled Japanese-bracket integral in dimension 2 -/

section ScaledJapaneseBracket

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integrability of the `2π`-scaled Japanese bracket `(1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-r / 2)`
whenever `finrank ℝ E < r`. -/
theorem integrable_one_add_two_pi_sq_norm_sq_rpow {r : ℝ}
    (hr : (finrank ℝ E : ℝ) < r) :
    Integrable (fun ξ : E ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-r / 2)) (volume : Measure E) := by
  have hrew : (fun ξ : E ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-r / 2)) =
      fun ξ ↦ (1 + ‖(2 * π) • ξ‖ ^ 2) ^ (-r / 2) := by
    ext ξ
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    congr 2; ring
  rw [hrew]
  exact (integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume) hr).comp_smul
    (by positivity : (2 * π : ℝ) ≠ 0)

/-- Exact evaluation of the `2π`-scaled Japanese bracket integral in dimension `2`:
for `finrank ℝ E = 2` and `2 < r`,
`∫ ξ : E, (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-r / 2) = 1 / (2 * π * (r - 2))`. -/
theorem integral_one_add_two_pi_sq_norm_sq_rpow_of_finrank_two
    (hE : finrank ℝ E = 2) {r : ℝ} (hr : 2 < r) :
    ∫ ξ : E, (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-r / 2) = 1 / (2 * π * (r - 2)) := by
  have hrew : (fun ξ : E ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-r / 2)) =
      fun ξ ↦ (1 + ‖(2 * π) • ξ‖ ^ 2) ^ (-r / 2) := by
    ext ξ
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    congr 2; ring
  have hr_dim : (finrank ℝ E : ℝ) < r := by rw [hE]; norm_num; exact hr
  have hxpos : 0 < (r - 2) / 2 := by linarith
  have hgamma : Real.Gamma (r / 2) = ((r - 2) / 2) * Real.Gamma ((r - 2) / 2) := by
    rw [show r / 2 = (r - 2) / 2 + 1 by ring, Real.Gamma_add_one hxpos.ne']
  have hgamma_pos : 0 < Real.Gamma ((r - 2) / 2) := Real.Gamma_pos_of_pos hxpos
  rw [hrew, Measure.integral_comp_smul volume (fun k : E ↦ (1 + ‖k‖ ^ 2) ^ (-r / 2)) (2 * π),
    TauCeti.integral_rpow_neg_one_add_norm_sq hr_dim, hE, Nat.cast_ofNat,
    abs_of_nonneg (by positivity), smul_eq_mul, hgamma]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hr2 : r - 2 ≠ 0 := by linarith
  norm_num
  field_simp

/-- Exact evaluation at `r = 6` (`-r / 2 = -3`) in dimension `2`:
`∫ ξ : E, (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-3 : ℝ) = 1 / (8 * π)`. -/
theorem integral_one_add_two_pi_sq_norm_sq_rpow_neg_three
    (hE : finrank ℝ E = 2) :
    ∫ ξ : E, (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-3 : ℝ) = 1 / (8 * π) := by
  have h := W1p.integral_one_add_two_pi_sq_norm_sq_rpow_of_finrank_two hE (r := 6) (by norm_num)
  simpa only [show (-(6 : ℝ)) / 2 = -3 by norm_num, show (6 : ℝ) - 2 = 4 by norm_num,
    mul_assoc, show (2 : ℝ) * (π * 4) = 8 * π by ring] using h

end ScaledJapaneseBracket

/-! ### Planar `W^{1,2}(E) ↪ L^q(E)` embeddings (`2 ≤ q < ∞`) and explicit `L³` constant -/

section PlanarEmbeddings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma eLpNorm_fourierValue_le_of_one_lt_le_two (hE : finrank ℝ E = 2)
    {p : ℝ≥0∞} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (u : W1p (volume : Measure E) ⊤ 2) :
    eLpNorm (W1p.fourierValue u : E → ℂ) p volume ≤
      ENNReal.ofReal ((1 / (2 * π * (2 * p.toReal / (2 - p.toReal) - 2))) ^
        (1 / p.toReal - 1 / 2)) * ‖u‖ₑ := by
  rcases hp₂.eq_or_lt with rfl | hp_lt
  · simp only [ENNReal.toReal_ofNat, sub_self, div_zero, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul, ← Lp.eNorm_def, ← ofReal_norm, W1p.norm_fourierValue]
    exact ENNReal.ofReal_le_ofReal (W1p.norm_value_le u)
  have hp_top : p ≠ ∞ := (hp_lt.trans_le le_top).ne
  have hp1_real : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp₁
  have hp2_real : p.toReal < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hp_top ENNReal.ofNat_ne_top).mpr hp_lt
  set s_real : ℝ := 2 * p.toReal / (2 - p.toReal)
  have hs_gt2 : 2 < s_real := by
    rw [show s_real = 2 * p.toReal / (2 - p.toReal) from rfl, lt_div_iff₀ (by linarith)]
    linarith
  have hs_pos : 0 < s_real := by linarith
  set s : ℝ≥0∞ := ENNReal.ofReal s_real
  have hs_toReal : s.toReal = s_real := ENNReal.toReal_ofReal hs_pos.le
  have htriple : ENNReal.HolderTriple s 2 p := by
    refine ENNReal.HolderTriple.of_toReal ?_
    rw [hs_toReal, ENNReal.toReal_ofNat]
    refine ⟨?_, hs_pos, zero_lt_two⟩
    dsimp only [s_real]
    have h2mp : 2 - p.toReal ≠ 0 := by linarith
    have hp0 : p.toReal ≠ 0 := by linarith
    field_simp
    ring
  let w_inv : E → ℝ := fun ξ ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-(1 / 2 : ℝ))
  let w_pos : E → ℂ := fun ξ ↦
    (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * W1p.fourierValue u ξ
  have hw_eq : w_inv • w_pos = W1p.fourierValue u := by
    ext ξ
    have hbase : 0 < 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by positivity
    change w_inv ξ • w_pos ξ = W1p.fourierValue u ξ
    dsimp only [w_inv, w_pos]
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hbase,
      neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hw_inv_cont : Continuous w_inv :=
    (by fun_prop : Continuous fun ξ : E ↦ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2).rpow_const fun _ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + (2 * π) ^ 2 * ‖_‖ ^ 2).ne'
  have hw_pos_meas : AEStronglyMeasurable w_pos volume :=
    ((Complex.continuous_ofReal.comp
      ((by fun_prop : Continuous fun ξ : E ↦ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2).rpow_const fun _ ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + (2 * π) ^ 2 * ‖_‖ ^ 2).ne')).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (W1p.fourierValue u))
  have hw_pos_sq : (fun ξ : E ↦ ‖w_pos ξ‖ ^ 2) =
      fun ξ ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * ‖W1p.fourierValue u ξ‖ ^ 2 := by
    ext ξ
    have hbase : 0 ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by positivity
    dsimp only [w_pos]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul hbase, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero,
      Real.rpow_one]
  have hw_pos_eLp : eLpNorm w_pos 2 volume = ‖u‖ₑ := by
    have hint_sq := W1p.integrable_one_add_two_pi_sq_norm_sq_mul_norm_fourierValue_sq u
    rw [← hw_pos_sq] at hint_sq
    have hlint : ∫⁻ ξ : E, ‖w_pos ξ‖ₑ ^ (2 : ℝ) = ∫⁻ ξ : E, ‖‖w_pos ξ‖ ^ 2‖ₑ := by
      refine lintegral_congr fun ξ ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two, Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hw_pos_meas,
      ENNReal.toReal_ofNat, hlint, ← ofReal_integral_norm_eq_lintegral_eNorm hint_sq,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by norm_num)]
    have hnorm_eq : ∫ ξ : E, ‖‖w_pos ξ‖ ^ 2‖ = ‖u‖ ^ 2 := by
      simpa only [Real.norm_of_nonneg (sq_nonneg _), hw_pos_sq] using
        W1p.integral_one_add_two_pi_sq_norm_sq_mul_norm_fourierValue_sq u
    rw [hnorm_eq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg u), ofReal_norm]
  have hw_inv_int : Integrable (fun ξ : E ↦ ‖w_inv ξ‖ ^ s_real) volume := by
    have hpow : (fun ξ : E ↦ ‖w_inv ξ‖ ^ s_real) =
        fun ξ ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-s_real / 2) := by
      ext ξ
      have hbase : 0 ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by positivity
      dsimp only [w_inv]
      rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_mul hbase]
      congr 1; ring
    rw [hpow]
    exact W1p.integrable_one_add_two_pi_sq_norm_sq_rpow (by rw [hE]; exact_mod_cast hs_gt2)
  have hw_inv_eLp : eLpNorm w_inv s volume =
      ENNReal.ofReal ((1 / (2 * π * (s_real - 2))) ^ (1 / p.toReal - 1 / 2)) := by
    have hs_ne0 : s ≠ 0 := ENNReal.ofReal_pos.mpr hs_pos |>.ne'
    have hs_top : s ≠ ∞ := ENNReal.ofReal_ne_top
    have hexp : 1 / s_real = 1 / p.toReal - 1 / 2 := by
      dsimp only [s_real]
      have hp0 : p.toReal ≠ 0 := by linarith
      field_simp
    have hlint : ∫⁻ ξ : E, ‖w_inv ξ‖ₑ ^ s_real = ∫⁻ ξ : E, ‖‖w_inv ξ‖ ^ s_real‖ₑ := by
      refine lintegral_congr fun ξ ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs_pos.le,
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
    have hpow : (fun ξ : E ↦ ‖‖w_inv ξ‖ ^ s_real‖) =
        fun ξ ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-s_real / 2) := by
      ext ξ
      have hbase : 0 ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by positivity
      dsimp only [w_inv]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (by positivity), ← Real.rpow_mul hbase]
      congr 1; ring
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs_ne0 hs_top hw_inv_cont.aestronglyMeasurable,
      hs_toReal, hlint, ← ofReal_integral_norm_eq_lintegral_eNorm hw_inv_int,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity)
        (one_div_nonneg.mpr hs_pos.le),
      hpow, W1p.integral_one_add_two_pi_sq_norm_sq_rpow_of_finrank_two hE hs_gt2, hexp]
  rw [← hw_eq]
  refine (eLpNorm_smul_le_mul_eLpNorm (hpqr := htriple)
    hw_inv_cont.aestronglyMeasurable hw_pos_meas).trans ?_
  rw [hw_inv_eLp, hw_pos_eLp]

/-- **Planar `W^{1,2}(E) ↪ L^q(E)` quantitative `eLpNorm` bound** for `2 ≤ q < ∞`:
for `finrank ℝ E = 2` and `u ∈ W^{1,2}(E)`, `eLpNorm (W1p.value u) q volume` is bounded by
`ENNReal.ofReal (((q.toReal - 2) / (8 * π)) ^ (1 / 2 - 1 / q.toReal)) * ‖u‖ₑ`. -/
theorem eLpNorm_value_le_of_two_le (hE : finrank ℝ E = 2) {q : ℝ≥0∞} (hq₂ : 2 ≤ q)
    (hq_top : q ≠ ∞) (u : W1p (volume : Measure E) ⊤ 2) :
    eLpNorm (W1p.value u : E → ℝ) q (volume : Measure E) ≤
      ENNReal.ofReal (((q.toReal - 2) / (8 * π)) ^ (1 / 2 - 1 / q.toReal)) * ‖u‖ₑ := by
  rcases hq₂.eq_or_lt with rfl | hq_gt
  · simp only [ENNReal.toReal_ofNat, sub_self, zero_div, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul]
    have hv : (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume (W1p.value u) : E → ℝ) =ᵐ[volume]
        W1p.value u :=
      .of_forall fun x ↦ coeFn_castLpₗᵢ restrict_top_volume (W1p.value u) x
    rw [← eLpNorm_congr_ae hv, ← Lp.eNorm_def, ← ofReal_norm,
      (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume).norm_map (W1p.value u), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (W1p.norm_value_le u)
  have hq₁ : 1 ≤ q := one_le_two.trans hq₂
  set p : ℝ≥0∞ := q.conjExponent
  have hpq : q.HolderConjugate p := ENNReal.HolderConjugate.conjExponent hq₁
  have hqp : p.HolderConjugate q := hpq.symm
  have hp_conj : p.conjExponent = q := hqp.conjExponent_eq
  have hp₁ : 1 < p := (hpq.lt_top_iff_one_lt).mp hq_top.lt_top
  have hp_le1 : 1 ≤ p := hp₁.le
  have : Fact (1 ≤ p) := ⟨hp_le1⟩
  have hp₂ : p ≤ 2 := by
    rw [← ENNReal.inv_le_inv, ← hpq.one_sub_inv]
    have hq_inv : q⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hq₂
    have h1 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
    exact ENNReal.le_sub_of_add_le_right
      (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq₁).ne')
      (calc (2 : ℝ≥0∞)⁻¹ + q⁻¹ ≤ 2⁻¹ + 2⁻¹ := by gcongr
        _ = 1 := h1)
  have hp_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hmem_F : MemLp (W1p.fourierValue u : E → ℂ) p volume :=
    (eLpNorm_fourierValue_le_of_one_lt_le_two hE hp₁ hp₂ u).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)
  let F_refl_fn : E → ℂ := fun ξ ↦ W1p.fourierValue u (-ξ)
  have hmem_refl : MemLp F_refl_fn p volume :=
    hmem_F.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure E))
  let F_refl : Lp ℂ p (volume : Measure E) := hmem_refl.toLp F_refl_fn
  let G : Lp ℂ p.conjExponent (volume : Measure E) := fourierTransformLp E p hp₂ F_refl
  have hG_eq : (G : E → ℂ) =ᵐ[volume] (W1p.complexValue u : E → ℂ) := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq G
      ((Lp.memLp (W1p.complexValue u)).locallyIntegrable one_le_two) fun φ ↦ ?_
    have hG_dist : (G : 𝓢'(E, ℂ)) = 𝓕 (F_refl : 𝓢'(E, ℂ)) :=
      fourierTransformLp_toTemperedDistribution_eq hp₂ F_refl
    rw [hG_dist, TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    have hint1 : ∫ ξ : E, (𝓕 φ) ξ • F_refl ξ =
        ∫ ξ : E, (𝓕 φ) ξ • W1p.fourierValue u (-ξ) :=
      integral_congr_ae (hmem_refl.coeFn_toLp.mono fun ξ hξ ↦ by dsimp only [F_refl]; rw [hξ])
    have hint2 : ∫ ξ : E, (𝓕 φ) ξ • W1p.fourierValue u (-ξ) =
        ∫ η : E, (𝓕 φ) (-η) • W1p.fourierValue u η := by
      have hneg := integral_neg_eq_self (μ := volume)
        (fun η : E ↦ (𝓕 φ) (-η) • W1p.fourierValue u η)
      simpa only [neg_neg] using hneg
    have hint3 : ∫ η : E, (𝓕 φ) (-η) • W1p.fourierValue u η =
        (𝓕⁻ ((W1p.fourierValue u : Lp ℂ 2 volume) : 𝓢'(E, ℂ))) φ := by
      rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      simp only [SchwartzMap.fourierInv_apply_eq_fourier_neg]
    have hinv : 𝓕⁻ ((W1p.fourierValue u : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
        (W1p.complexValue u : 𝓢'(E, ℂ)) := by
      rw [W1p.fourierValue_def, ← Lp.fourier_toTemperedDistribution_eq,
        FourierTransform.fourierInv_fourier_eq]
    rw [hint1, hint2, hint3, hinv, Lp.toTemperedDistribution_apply]
  have heLp_val : eLpNorm (W1p.value u : E → ℝ) q volume =
      eLpNorm (G : E → ℂ) p.conjExponent volume := by
    have h1 : eLpNorm (W1p.value u : E → ℝ) q volume = eLpNorm (G : E → ℂ) q volume := by
      calc eLpNorm (W1p.value u : E → ℝ) q volume
          = eLpNorm (W1p.complexValue u : E → ℂ) q volume := by
            refine eLpNorm_congr_norm_ae ((Lp.aestronglyMeasurable (W1p.value u)).mono_measure
                (by rw [restrict_top_volume]))
              (Lp.aestronglyMeasurable (W1p.complexValue u)) ?_
            filter_upwards [W1p.complexValue_ae u] with x hx
            rw [hx, Complex.norm_real]
        _ = eLpNorm (G : E → ℂ) q volume := eLpNorm_congr_ae hG_eq.symm
    rw [h1]
    congr 1
    exact hp_conj.symm
  have heLp_refl : eLpNorm (F_refl : E → ℂ) p volume =
      eLpNorm (W1p.fourierValue u : E → ℂ) p volume := by
    rw [eLpNorm_congr_ae hmem_refl.coeFn_toLp]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (W1p.fourierValue u))
      (Measure.measurePreserving_neg (volume : Measure E))
  have hconst_eq :
      (1 / (2 * π * (2 * p.toReal / (2 - p.toReal) - 2))) ^ (1 / p.toReal - 1 / 2) =
        ((q.toReal - 2) / (8 * π)) ^ (1 / 2 - 1 / q.toReal) := by
    have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le hq₁).ne' hq_top
    have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans hp₁).ne' hp_top
    have hconj_real : p.toReal.HolderConjugate q.toReal :=
      ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
    have hinv_sum : 1 / p.toReal + 1 / q.toReal = 1 := by
      simpa [one_div] using hconj_real.inv_add_inv_eq_one
    have hq_gt2 : 2 < q.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hq_top).mpr hq_gt
    have hp_lt2 : p.toReal < 2 := by
      have hq_inv : 1 / q.toReal < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hq_gt2
      have hp_inv : 1 / 2 < 1 / p.toReal := by linarith
      exact (one_div_lt_one_div zero_lt_two hp_pos).mp hp_inv
    have h2mp : 2 - p.toReal ≠ 0 := by linarith
    have hqm1 : q.toReal - 1 ≠ 0 := by linarith
    have hqm2 : q.toReal - 2 ≠ 0 := by linarith
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hp_eq : p.toReal = q.toReal / (q.toReal - 1) := by
      rw [eq_div_iff hqm1]
      field_simp at hinv_sum
      linarith
    have h2p : 2 - p.toReal = (q.toReal - 2) / (q.toReal - 1) := by
      rw [hp_eq]; field_simp; ring
    have hden : 2 * p.toReal / (2 - p.toReal) - 2 = 4 / (q.toReal - 2) := by
      rw [h2p, hp_eq]; field_simp; ring
    have hbase : 1 / (2 * π * (2 * p.toReal / (2 - p.toReal) - 2)) = (q.toReal - 2) / (8 * π) := by
      rw [hden]; field_simp; ring
    have hexp : 1 / p.toReal - 1 / 2 = 1 / 2 - 1 / q.toReal := by linarith
    rw [hbase, hexp]
  calc eLpNorm (W1p.value u : E → ℝ) q volume
      = eLpNorm (G : E → ℂ) p.conjExponent volume := heLp_val
    _ ≤ eLpNorm (F_refl : E → ℂ) p volume := eLpNorm_fourierTransformLp_le hp₂ F_refl
    _ = eLpNorm (W1p.fourierValue u : E → ℂ) p volume := heLp_refl
    _ ≤ ENNReal.ofReal ((1 / (2 * π * (2 * p.toReal / (2 - p.toReal) - 2))) ^
          (1 / p.toReal - 1 / 2)) * ‖u‖ₑ :=
        eLpNorm_fourierValue_le_of_one_lt_le_two hE hp₁ hp₂ u
    _ = ENNReal.ofReal (((q.toReal - 2) / (8 * π)) ^ (1 / 2 - 1 / q.toReal)) * ‖u‖ₑ := by
        rw [hconst_eq]

/-- **Planar `W^{1,2}(E) ↪ L^q(E)` embedding** (`2 ≤ q < ∞`): every `u ∈ W^{1,2}(E)` has
`W1p.value u ∈ L^q(E)` when `finrank ℝ E = 2`. -/
theorem memLp_value_of_two_le (hE : finrank ℝ E = 2) {q : ℝ≥0∞} (hq₂ : 2 ≤ q)
    (hq_top : q ≠ ∞) (u : W1p (volume : Measure E) ⊤ 2) :
    MemLp (W1p.value u : E → ℝ) q (volume : Measure E) :=
  memLp_iff.mpr ((W1p.eLpNorm_value_le_of_two_le hE hq₂ hq_top u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top))

/-- Quantitative `L^q(E)` norm bound for `2 ≤ q < ∞` on `W^{1,2}(E)` when `finrank ℝ E = 2`. -/
theorem norm_toLp_value_le_of_two_le (hE : finrank ℝ E = 2) {q : ℝ≥0∞} (hq₂ : 2 ≤ q)
    (hq_top : q ≠ ∞) (u : W1p (volume : Measure E) ⊤ 2) :
    ‖(W1p.memLp_value_of_two_le hE hq₂ hq_top u).toLp (W1p.value u)‖ ≤
      ((q.toReal - 2) / (8 * π)) ^ (1 / 2 - 1 / q.toReal) * ‖u‖ := by
  have hmem := W1p.memLp_value_of_two_le hE hq₂ hq_top u
  have hq0 : 0 ≤ q.toReal - 2 := by
    have : (2 : ℝ) ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq₂
    linarith
  have hconst_nn : 0 ≤ ((q.toReal - 2) / (8 * π)) ^ (1 / 2 - 1 / q.toReal) :=
    Real.rpow_nonneg (div_nonneg hq0 (by positivity)) _
  rw [Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]
  have hle := W1p.eLpNorm_value_le_of_two_le hE hq₂ hq_top u
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hconst_nn] at hle
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (mul_nonneg hconst_nn (norm_nonneg u))] at hto

/-- Explicit planar `L³` membership: for `finrank ℝ E = 2` and `u ∈ W^{1,2}(E)`,
`W1p.value u ∈ L³(E)`. -/
theorem memLp_three_value (hE : finrank ℝ E = 2)
    (u : W1p (volume : Measure E) ⊤ 2) :
    MemLp (W1p.value u : E → ℝ) 3 (volume : Measure E) :=
  W1p.memLp_value_of_two_le hE (by norm_num) (by norm_num) u

/-- Explicit planar `L³` `eLpNorm` bound: for `finrank ℝ E = 2` and `u ∈ W^{1,2}(E)`,
`eLpNorm (W1p.value u) 3 volume ≤ ENNReal.ofReal ((1 / (8 * π)) ^ (1 / 6 : ℝ)) * ‖u‖ₑ`. -/
theorem eLpNorm_three_value_le (hE : finrank ℝ E = 2)
    (u : W1p (volume : Measure E) ⊤ 2) :
    eLpNorm (W1p.value u : E → ℝ) 3 (volume : Measure E) ≤
      ENNReal.ofReal ((1 / (8 * π)) ^ (1 / 6 : ℝ)) * ‖u‖ₑ := by
  have h := W1p.eLpNorm_value_le_of_two_le hE (q := 3) (by norm_num) (by norm_num) u
  simpa only [ENNReal.toReal_ofNat, show (3 : ℝ) - 2 = 1 by norm_num,
    show (1 / 2 : ℝ) - 1 / 3 = 1 / 6 by norm_num] using h

/-- Explicit planar `L³` norm bound: for `finrank ℝ E = 2` and `u ∈ W^{1,2}(E)`,
`‖(memLp_three_value hE u).toLp (W1p.value u)‖ ≤ (1 / (8 * π)) ^ (1 / 6 : ℝ) * ‖u‖`. -/
theorem norm_three_toLp_value_le (hE : finrank ℝ E = 2)
    (u : W1p (volume : Measure E) ⊤ 2) :
    ‖(W1p.memLp_three_value hE u).toLp (W1p.value u)‖ ≤
      (1 / (8 * π)) ^ (1 / 6 : ℝ) * ‖u‖ := by
  have h := W1p.norm_toLp_value_le_of_two_le hE (q := 3) (by norm_num) (by norm_num) u
  simpa only [ENNReal.toReal_ofNat, show (3 : ℝ) - 2 = 1 by norm_num,
    show (1 / 2 : ℝ) - 1 / 3 = 1 / 6 by norm_num] using h

/-- Explicit cubed planar `L³` bound matching the inhomogeneous abelian Higgs estimate:
`‖(memLp_three_value hE u).toLp (W1p.value u)‖ ^ 3 ≤ √(π / 2) * ‖u‖ ^ 3`. -/
theorem norm_three_toLp_value_cube_le_sqrt_pi_div_two (hE : finrank ℝ E = 2)
    (u : W1p (volume : Measure E) ⊤ 2) :
    ‖(W1p.memLp_three_value hE u).toLp (W1p.value u)‖ ^ 3 ≤ √(π / 2) * ‖u‖ ^ 3 := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hle := W1p.norm_three_toLp_value_le hE u
  have hcube := pow_le_pow_left₀
    (norm_nonneg ((W1p.memLp_three_value hE u).toLp (W1p.value u))) hle 3
  rw [mul_pow, ← Real.rpow_natCast ((1 / (8 * π)) ^ (1 / 6 : ℝ)) 3,
    ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
    show (1 / 6 : ℝ) * 3 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hcube
  have hconst : √(1 / (8 * π)) ≤ √(π / 2) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by positivity) zero_lt_two, one_mul]
    nlinarith [Real.two_le_pi]
  exact hcube.trans (mul_le_mul_of_nonneg_right hconst (by positivity))

end PlanarEmbeddings

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Non-vacuity witness: on `EuclideanSpace ℝ (Fin 2)`, a smooth compactly supported bump
function produces an element `u ∈ W^{1,2}(ℝ²)` with strictly positive `W^{1,2}`, `L²`, and `L³`
norms. -/
theorem exists_nonzero_w12_planar :
    ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2,
      0 < ‖u‖ ∧ 0 < ‖W1p.value u‖ ∧
        0 < ‖(W1p.memLp_three_value (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) u).toLp
          (W1p.value u)‖ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨u, hu_val, -, -, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (p := 2)
    (b.contDiff (n := 1)) b.hasCompactSupport
  have hne2 : W1p.value u ≠ 0 := by
    intro h0
    have hu0 : u = 0 := W1p.ext_value (by simpa [← W1p.valueL_apply] using h0)
    have hcu : W1p.complexValue u = 0 := by rw [hu0, W1p.complexValue_zero]
    have haeC : (W1p.complexValue u : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume] 0 := by
      rw [hcu]
      exact Lp.coeFn_zero ℂ 2 volume
    have hzero : (b : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume] 0 := by
      filter_upwards [hu_val, W1p.complexValue_ae u, haeC] with x hx1 hx2 hx3
      rw [← hx1]
      apply Complex.ofReal_injective
      rw [← hx2, hx3]
      simp
    have hcont : Continuous (b : EuclideanSpace ℝ (Fin 2) → ℝ) := b.continuous
    have heq0 : (b : EuclideanSpace ℝ (Fin 2) → ℝ) = 0 :=
      (hcont.ae_eq_iff_eq volume continuous_const).mp hzero
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have hzero0 : b 0 = 0 := congrFun heq0 0
    linarith
  have hv_pos : 0 < ‖W1p.value u‖ := norm_pos_iff.mpr hne2
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hv_pos (W1p.norm_value_le u)
  have h3 := (W1p.memLp_three_value (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) u)
  have hne3 : h3.toLp (W1p.value u) ≠ 0 := by
    intro h0
    have hae_val : (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume] 0 := by
      filter_upwards [h3.coeFn_toLp, Lp.coeFn_zero ℝ 3 volume] with x hx1 hx2
      rw [← hx1]
      simp [h0]
    have hcu_zero : W1p.complexValue u = 0 := by
      refine Lp.ext ?_
      filter_upwards [W1p.complexValue_ae u, hae_val, Lp.coeFn_zero ℂ 2 volume]
        with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      simp
    have hnorm0 : ‖W1p.value u‖ = 0 := by
      rw [← W1p.norm_complexValue u, hcu_zero, norm_zero]
    linarith
  exact ⟨u, hu_pos, hv_pos, norm_pos_iff.mpr hne3⟩

/-- Sharpness witness: the constant function `1` on `EuclideanSpace ℝ (Fin 2)` does not belong to
`W^{1,2}(ℝ²)`. -/
theorem not_exists_w12_value_ae_eq_one :
    ¬ ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2,
      (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
  rintro ⟨u, hu⟩
  have hmem : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    (W1p.memLp_value u).ae_eq hu
  have hfin := (memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp hmem
  rcases hfin with h1 | hvol
  · exact one_ne_zero h1
  · exact hvol.ne (measure_univ_of_isAddLeftInvariant (volume : Measure (EuclideanSpace ℝ (Fin 2))))

private def planarToProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma volume_preserving_planarToProd :
    MeasurePreserving planarToProd (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- Sharpness witness: `L²(ℝ²) ⊈ L³(ℝ²)`, showing that the weak gradient regularity in
`W^{1,2}(ℝ²)` is essential for `W1p.memLp_three_value`. -/
theorem exists_memLp_two_not_memLp_three :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ MemLp f 3 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    planarToProd ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := S.indicator fun z ↦ (z 0) ^ (-2 / 5 : ℝ)
  have hS : MeasurableSet S :=
    (measurableSet_Ioo.prod measurableSet_Ioo).preimage planarToProd.measurable
  have hf_meas : AEStronglyMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable.pow_const
      (-2 / 5 : ℝ)).indicator hS).aestronglyMeasurable
  have hfactor : ∀ (p : ℝ) (hp : 0 < p),
      (fun q : ℝ × ℝ ↦ ‖f (planarToProd.symm q)‖ ^ p) =
        fun q : ℝ × ℝ ↦
          (Set.Ioo (0 : ℝ) 1).indicator (fun x : ℝ ↦ x ^ ((-2 / 5 : ℝ) * p)) q.1 *
            (Set.Ioo (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) q.2 := fun p hp ↦ by
    ext ⟨x, y⟩
    have hmem : planarToProd.symm (x, y) ∈ S ↔ x ∈ Set.Ioo (0 : ℝ) 1 ∧ y ∈ Set.Ioo (0 : ℝ) 1 := by
      simp [S]
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, mul_one]
      have hfm : f (planarToProd.symm (x, y)) = x ^ (-2 / 5 : ℝ) := by
        simp only [f, Set.indicator_of_mem (hmem.mpr ⟨hx, hy⟩)]
        rfl
      rw [hfm, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul hx.1.le]
    · simp [f, hmem, hx, hy, Real.zero_rpow hp.ne']
    · simp [f, hmem, hx, hy, Real.zero_rpow hp.ne']
    · simp [f, hmem, hx, hy, Real.zero_rpow hp.ne']
  have hvol_Ioo : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) < ∞ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  refine ⟨f, ?_, ?_⟩
  · rw [← integrable_norm_rpow_iff hf_meas two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    rw [← volume_preserving_planarToProd.symm.integrable_comp_emb
      planarToProd.symm.measurableEmbedding]
    change Integrable (fun q : ℝ × ℝ ↦ ‖f (planarToProd.symm q)‖ ^ (2 : ℝ)) volume
    rw [hfactor 2 two_pos, Measure.volume_eq_prod]
    have hx_int : Integrable
        ((Set.Ioo (0 : ℝ) 1).indicator (fun x : ℝ ↦ x ^ ((-2 / 5 : ℝ) * 2))) volume := by
      rw [integrable_indicator_iff measurableSet_Ioo,
        intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      norm_num
    have hy_int : Integrable ((Set.Ioo (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume := by
      rw [integrable_indicator_iff measurableSet_Ioo]
      exact integrableOn_const hvol_Ioo.ne
    exact hx_int.mul_prod hy_int
  · intro hf3
    have hint3 := (integrable_norm_rpow_iff (p := 3) hf_meas (by norm_num)
      ENNReal.ofNat_ne_top).mpr hf3
    simp only [ENNReal.toReal_ofNat] at hint3
    rw [← volume_preserving_planarToProd.symm.integrable_comp_emb
      planarToProd.symm.measurableEmbedding] at hint3
    change Integrable (fun q : ℝ × ℝ ↦ ‖f (planarToProd.symm q)‖ ^ (3 : ℝ)) volume at hint3
    rw [hfactor 3 (by norm_num), Measure.volume_eq_prod] at hint3
    have hae_y := hint3.prod_left_ae
    have hpos_Ioo : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) ≠ 0 := by
      rw [Real.volume_Ioo]; norm_num
    obtain ⟨y, hy_mem, hy_int⟩ : ∃ y ∈ Set.Ioo (0 : ℝ) 1,
        Integrable (fun x : ℝ ↦
          (Set.Ioo (0 : ℝ) 1).indicator (fun x : ℝ ↦ x ^ ((-2 / 5 : ℝ) * 3)) x *
            (Set.Ioo (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) y) volume := by
      by_contra h
      push Not at h
      exact hpos_Ioo (measure_mono_null (fun y hy ↦ h y hy) (ae_iff.mp hae_y))
    simp only [Set.indicator_of_mem hy_mem, mul_one] at hy_int
    rw [integrable_indicator_iff measurableSet_Ioo,
      intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hy_int
    norm_num at hy_int

end Witnesses

end TauCeti.W1p
