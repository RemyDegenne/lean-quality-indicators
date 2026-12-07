module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, Suddhasattwa Das, "Image
   denoising as a conditional expectation", arXiv:2505.21546 (v1),
   https://arxiv.org/abs/2505.21546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21546.Defs
public import PaperLib.Analysis.PositiveDefinite.UniversalKernel
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel

import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Gaussian, Markov-Normalized, and Diffusion Kernels for `arXiv:2505.21546v1`

Defines and analyzes the Gaussian kernel (`eqn:def:GaussK`), Markov-normalized Gaussian kernel
(`eqn:def:GaussMrkv`), right and left degree functions (`eqn:def:kdiff`), Coifman–Lafon diffusion
kernel (`eqn:def:kdiff`), and symmetrized diffusion kernel (`eqn:symm`) from Sections 2 and 4 of
Chakroborty and Das (2025), together with the repaired range identity (`M_{ρ⁻¹}`) and a 2-point
counterexample on `[0, 1]²` refuting the literal `M_ρ` range claim (`main.tex:754`).

## Main declarations

- `gaussianKernel`: radial Gaussian kernel `exp (-(1 / δ) * dist x y ^ 2)` (`eqn:def:GaussK`),
  with strict positive definiteness and universality on compact subsets of Euclidean spaces.
- `markovGaussianDenom`, `markovGaussianKernel`: row-normalized Markov Gaussian kernel
  (`eqn:def:GaussMrkv`) and unit row-integral property (`main.tex:214`).
- `rightDegree`, `literalLeftDegree`, `leftDegree`: degree functions (`eqn:def:kdiff`), including
  collapse of `literalLeftDegree` to `1` (`main.tex:738` typo) and positivity of Coifman–Lafon
  `leftDegree`.
- `diffusionKernel`, `symmWeight`, `symmDiffusionKernel`: Coifman–Lafon diffusion kernel
  (`eqn:def:kdiff`), similarity weight `ρ(z) = √(deg_l(z)) / √(deg_r(z))`, and symmetrized
  diffusion kernel (`eqn:symm`), with symmetry, conjugation identity, and strict positive
  definiteness.
- `diffusionKernel_integral_mul_symmWeight`, `range_diffusionKernel_eq_inv_symmWeight`:
  repaired operator and range identity `ran K_diff = ran (M_{ρ⁻¹} ∘ K̃_diff)`.
- `not_range_diffusionKernel_eq_symmWeight_main_tex_754`: 2-point counterexample on `[0, 1]²`
  showing `ran K_diff ≠ ran (M_ρ ∘ K̃_diff)`.

## Source correspondence

From `main.tex` (`arXiv:2505.21546v1`):
- `main.tex:202–206`: `gaussianKernel`, strict positive definiteness.
- `main.tex:210–214`: `markovGaussianDenom`, `markovGaussianKernel`,
  `integral_markovGaussianKernel_eq_one`.
- `main.tex:735–740`: `rightDegree`, `literalLeftDegree`, `leftDegree`,
  `diffusionKernel`.
- `main.tex:744–756`: `symmWeight`, `symmDiffusionKernel`,
  `symmWeight_mul_diffusionKernel_mul_inv`, `range_diffusionKernel_eq_inv_symmWeight`,
  `not_range_diffusionKernel_eq_symmWeight_main_tex_754`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_21546

/-! ### Gaussian Kernel (`eqn:def:GaussK`) -/

/-- Gaussian kernel `k_{Gauss, δ}(x, y) := exp (-(1 / δ) * dist x y ^ 2)` on a pseudometric space
(`eqn:def:GaussK`). -/
def gaussianKernel {Z : Type*} [PseudoMetricSpace Z] (δ : ℝ) (x y : Z) : ℝ :=
  Real.exp (-(1 / δ) * dist x y ^ 2)

/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def {Z : Type*} [PseudoMetricSpace Z] (δ : ℝ) (x y : Z) :
    gaussianKernel δ x y = Real.exp (-(1 / δ) * dist x y ^ 2) := by
  rfl

/-- Pointwise evaluation of `gaussianKernel`. -/
@[simp, grind =]
theorem gaussianKernel_apply {Z : Type*} [PseudoMetricSpace Z] (δ : ℝ) (x y : Z) :
    gaussianKernel δ x y = Real.exp (-(1 / δ) * dist x y ^ 2) := by
  rfl

/-- Diagonal evaluation `gaussianKernel δ x x = 1`. -/
theorem gaussianKernel_self {Z : Type*} [PseudoMetricSpace Z] (δ : ℝ) (x : Z) :
    gaussianKernel δ x x = 1 := by
  simp [gaussianKernel_apply]

/-- Symmetry of `gaussianKernel`. -/
theorem gaussianKernel_symm {Z : Type*} [PseudoMetricSpace Z] (δ : ℝ) (x y : Z) :
    gaussianKernel δ x y = gaussianKernel δ y x := by
  simp [gaussianKernel_apply, dist_comm]

/-- Strict positivity of `gaussianKernel`. -/
theorem gaussianKernel_pos {Z : Type*} [PseudoMetricSpace Z] (δ : ℝ) (x y : Z) :
    0 < gaussianKernel δ x y :=
  Real.exp_pos _

/-- Upper bound `gaussianKernel δ x y ≤ 1` for `0 ≤ δ`. -/
theorem gaussianKernel_le_one {Z : Type*} [PseudoMetricSpace Z] {δ : ℝ} (hδ : 0 ≤ δ) (x y : Z) :
    gaussianKernel δ x y ≤ 1 := by
  rw [gaussianKernel_apply, Real.exp_le_one_iff]
  have h1 : 0 ≤ 1 / δ := one_div_nonneg.mpr hδ
  have h2 : 0 ≤ dist x y ^ 2 := sq_nonneg _
  nlinarith

/-- Joint continuity of `gaussianKernel δ` on `Z × Z`. -/
theorem continuous_gaussianKernel {Z : Type*} [PseudoMetricSpace Z] (δ : ℝ) :
    Continuous (Function.uncurry (gaussianKernel (Z := Z) δ)) := by
  refine Real.continuous_exp.comp ?_
  exact continuous_const.mul (continuous_dist.pow 2)

/-- Identification of `gaussianKernel δ` on a seminormed space with `RadialBasis.gaussianKernel`. -/
theorem gaussianKernel_eq_radialBasis {E : Type*} [SeminormedAddCommGroup E]
    (δ : ℝ) (x y : E) :
    gaussianKernel δ x y = RadialBasis.gaussianKernel (1 / δ) x y := by
  rw [gaussianKernel_apply, RadialBasis.gaussianKernel_def, dist_eq_norm]

/-- Identification of `gaussianKernel δ` on a seminormed space with
`PositiveDefinite.gaussianKernel`. -/
theorem gaussianKernel_eq_positiveDefinite {E : Type*} [SeminormedAddCommGroup E]
    (δ : ℝ) (x y : E) :
    gaussianKernel δ x y = PositiveDefinite.gaussianKernel (2 / δ) x y := by
  rw [gaussianKernel_apply, PositiveDefinite.gaussianKernel_def, dist_eq_norm]
  congr 1
  ring

/-- Strict positive definiteness of `gaussianKernel δ` on any real inner product space for
`0 < δ`. -/
theorem isStrictlyPosDef_gaussianKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {δ : ℝ} (hδ : 0 < δ) :
    Matrix.IsStrictlyPosDef (gaussianKernel (Z := E) δ) := by
  rw [Matrix.isStrictlyPosDef_iff]
  refine ⟨?_, fun n x hx ↦ ?_⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact gaussianKernel_symm δ y x
  · have hpd := (RadialBasis.isStrictlyPosDefKernel_gaussianKernel (V := E)
      (one_div_pos.mpr hδ)).posDef_of_injective hx
    have heq : (Matrix.of fun i j : Fin n ↦ gaussianKernel δ (x i) (x j)) =
        Matrix.of fun i j : Fin n ↦ RadialBasis.gaussianKernel (1 / δ) (x i) (x j) := by
      ext i j
      exact gaussianKernel_eq_radialBasis δ (x i) (x j)
    exact heq ▸ hpd

/-- Strict positive definiteness of `gaussianKernel δ` restricted to any subset `S : Set E` for
`0 < δ`. -/
theorem isStrictlyPosDef_gaussianKernel_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {δ : ℝ} (hδ : 0 < δ) (S : Set E) :
    Matrix.IsStrictlyPosDef (fun x y : S ↦ gaussianKernel δ (x : E) (y : E)) :=
  (isStrictlyPosDef_gaussianKernel (E := E) hδ).comp_injective Subtype.val_injective

/-- `gaussianKernel δ` restricted to any subset `S : Set E` is a continuous strictly positive
definite kernel (`IsContinuousSPD`) for `0 < δ`. -/
theorem isContinuousSPD_gaussianKernel_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {δ : ℝ} (hδ : 0 < δ) (S : Set E) :
    IsContinuousSPD (fun x y : S ↦ gaussianKernel δ (x : E) (y : E)) := by
  rw [isContinuousSPD_iff]
  refine ⟨?_, isStrictlyPosDef_gaussianKernel_subtype hδ S⟩
  exact (continuous_gaussianKernel (Z := E) δ).comp
    (continuous_subtype_val.prodMap continuous_subtype_val)

/-- `gaussianKernel δ` restricted to any compact subset `S : Set E` of a finite-dimensional real
inner product space is universal (`TauCeti.IsUniversalKernel`) for `0 < δ`. -/
theorem isUniversalKernel_gaussianKernel_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {δ : ℝ} (hδ : 0 < δ)
    {S : Set E} (hS : IsCompact S) :
    TauCeti.IsUniversalKernel (fun x y : S ↦ gaussianKernel δ (x : E) (y : E)) := by
  have heq : (fun x y : S ↦ gaussianKernel δ (x : E) (y : E)) =
      fun x y : S ↦ PositiveDefinite.gaussianKernel (2 / δ) (x : E) (y : E) := by
    ext x y
    exact gaussianKernel_eq_positiveDefinite δ (x : E) (y : E)
  rw [heq]
  exact PositiveDefinite.isUniversalKernel_gaussianKernel_subtype (div_pos two_pos hδ) hS

/-! ### Markov-Normalized Gaussian Kernel (`eqn:def:GaussMrkv`) -/

private theorem integrable_gaussianKernel_right {Z : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (β : Measure Z) [IsFiniteMeasure β]
    {δ : ℝ} (hδ : 0 ≤ δ) (x : Z) :
    Integrable (fun y ↦ gaussianKernel δ x y) β := by
  have hcont : Continuous (fun y ↦ gaussianKernel δ x y) :=
    (continuous_gaussianKernel δ).comp (continuous_const.prodMk continuous_id)
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianKernel_pos δ x y).le]
  exact gaussianKernel_le_one hδ x y

/-- Row normalization denominator `∫ x'', k_{Gauss, δ}(x, x'') dβ(x'')` (`eqn:def:GaussMrkv`). -/
def markovGaussianDenom {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (β : Measure Z) (δ : ℝ) (x : Z) : ℝ :=
  ∫ x'', gaussianKernel δ x x'' ∂β

/-- Definitional unfolding of `markovGaussianDenom`. -/
theorem markovGaussianDenom_def {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (β : Measure Z) (δ : ℝ) (x : Z) :
    markovGaussianDenom β δ x = ∫ x'', gaussianKernel δ x x'' ∂β := by
  rfl

/-- Pointwise evaluation of `markovGaussianDenom`. -/
@[simp, grind =]
theorem markovGaussianDenom_apply {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (β : Measure Z) (δ : ℝ) (x : Z) :
    markovGaussianDenom β δ x = ∫ x'', gaussianKernel δ x x'' ∂β := by
  rfl

/-- Nonnegativity of `markovGaussianDenom`. -/
theorem markovGaussianDenom_nonneg {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (β : Measure Z) (δ : ℝ) (x : Z) :
    0 ≤ markovGaussianDenom β δ x :=
  integral_nonneg fun y ↦ (gaussianKernel_pos δ x y).le

/-- Strict positivity of `markovGaussianDenom` for `0 < δ` against any Borel probability
measure. -/
theorem markovGaussianDenom_pos {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (β : Measure Z) [IsProbabilityMeasure β]
    {δ : ℝ} (hδ : 0 < δ) (x : Z) :
    0 < markovGaussianDenom β δ x := by
  rw [markovGaussianDenom_apply, integral_pos_iff_support_of_nonneg
    (fun y ↦ (gaussianKernel_pos δ x y).le) (integrable_gaussianKernel_right β hδ.le x)]
  have hsupp : Function.support (fun y ↦ gaussianKernel δ x y) = univ := by
    ext y
    simp
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Markov-normalized Gaussian kernel (`eqn:def:GaussMrkv`). -/
def markovGaussianKernel {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (β : Measure Z) (δ : ℝ) (x x' : Z) : ℝ :=
  gaussianKernel δ x x' / markovGaussianDenom β δ x

/-- Definitional unfolding of `markovGaussianKernel`. -/
theorem markovGaussianKernel_def {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (β : Measure Z) (δ : ℝ) (x x' : Z) :
    markovGaussianKernel β δ x x' = gaussianKernel δ x x' / markovGaussianDenom β δ x := by
  rfl

/-- Pointwise evaluation of `markovGaussianKernel`. -/
@[simp, grind =]
theorem markovGaussianKernel_apply {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (β : Measure Z) (δ : ℝ) (x x' : Z) :
    markovGaussianKernel β δ x x' = gaussianKernel δ x x' / markovGaussianDenom β δ x := by
  rfl

/-- Nonnegativity of `markovGaussianKernel`. -/
theorem markovGaussianKernel_nonneg {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (β : Measure Z) (δ : ℝ) (x x' : Z) :
    0 ≤ markovGaussianKernel β δ x x' :=
  div_nonneg (gaussianKernel_pos δ x x').le (markovGaussianDenom_nonneg β δ x)

/-- Unit row-integral property `∫ x', k_{Gauss, Mrkv δ}^β(x, x') dβ(x') = 1`. -/
theorem integral_markovGaussianKernel_eq_one {Z : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (β : Measure Z) [IsProbabilityMeasure β]
    {δ : ℝ} (hδ : 0 < δ) (x : Z) :
    ∫ x', markovGaussianKernel β δ x x' ∂β = 1 := by
  simp only [markovGaussianKernel_apply, div_eq_mul_inv]
  rw [integral_mul_const, ← markovGaussianDenom_def]
  exact mul_inv_cancel₀ (markovGaussianDenom_pos β hδ x).ne'

/-! ### Degree Functions and Diffusion Kernels (`eqn:def:kdiff`, `eqn:symm`) -/

/-- Right degree `deg_r(x) := ∫ y, k_{Gauss, δ₂}(x, y) dμ(y)` (`eqn:def:kdiff`). -/
def rightDegree {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x : Z) : ℝ :=
  ∫ y, gaussianKernel δ₂ x y ∂μ

/-- Definitional unfolding of `rightDegree`. -/
theorem rightDegree_def {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x : Z) :
    rightDegree μ δ₂ x = ∫ y, gaussianKernel δ₂ x y ∂μ := by
  rfl

/-- Pointwise evaluation of `rightDegree`. -/
@[simp, grind =]
theorem rightDegree_apply {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x : Z) :
    rightDegree μ δ₂ x = ∫ y, gaussianKernel δ₂ x y ∂μ := by
  rfl

/-- `rightDegree` coincides definitionally with `markovGaussianDenom`. -/
theorem rightDegree_eq_markovGaussianDenom {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x : Z) :
    rightDegree μ δ₂ x = markovGaussianDenom μ δ₂ x := by
  rfl

/-- Nonnegativity of `rightDegree`. -/
theorem rightDegree_nonneg {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x : Z) :
    0 ≤ rightDegree μ δ₂ x :=
  markovGaussianDenom_nonneg μ δ₂ x

/-- Strict positivity of `rightDegree` for `0 < δ₂` against a Borel probability measure. -/
theorem rightDegree_pos {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂) (x : Z) :
    0 < rightDegree μ δ₂ x :=
  markovGaussianDenom_pos μ hδ₂ x

/-- Continuity of `rightDegree μ δ₂` for `0 ≤ δ₂` against any finite Borel measure. -/
theorem continuous_rightDegree {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    {δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂) :
    Continuous (rightDegree μ δ₂) := by
  refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_
  · intro x
    exact ((continuous_gaussianKernel δ₂).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro x
    refine .of_forall fun y ↦ ?_
    rw [Real.norm_of_nonneg (gaussianKernel_pos δ₂ x y).le]
    exact gaussianKernel_le_one hδ₂ x y
  · refine .of_forall fun y ↦ ?_
    exact (continuous_gaussianKernel δ₂).comp (continuous_id.prodMk continuous_const)

/-- Literal left degree `∫ y, k_{Gauss, δ₂}(x, y) * deg_r(x)⁻¹ dμ(y)` from the source typo in
`eqn:def:kdiff`. -/
def literalLeftDegree {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x : Z) : ℝ :=
  ∫ y, gaussianKernel δ₂ x y * (rightDegree μ δ₂ x)⁻¹ ∂μ

/-- Definitional unfolding of `literalLeftDegree`. -/
theorem literalLeftDegree_def {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x : Z) :
    literalLeftDegree μ δ₂ x = ∫ y, gaussianKernel δ₂ x y * (rightDegree μ δ₂ x)⁻¹ ∂μ := by
  rfl

/-- Pointwise evaluation of `literalLeftDegree`. -/
@[simp, grind =]
theorem literalLeftDegree_apply {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x : Z) :
    literalLeftDegree μ δ₂ x = ∫ y, gaussianKernel δ₂ x y * (rightDegree μ δ₂ x)⁻¹ ∂μ := by
  rfl

/-- Collapse of `literalLeftDegree` to `1` for `0 < δ₂` against a Borel probability measure. -/
theorem literalLeftDegree_eq_one {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂) (x : Z) :
    literalLeftDegree μ δ₂ x = 1 := by
  rw [literalLeftDegree_apply, integral_mul_const, ← rightDegree_def]
  exact mul_inv_cancel₀ (rightDegree_pos μ hδ₂ x).ne'

/-- Coifman–Lafon left degree `deg_l(x) := ∫ y, k_{Gauss, δ₂}(x, y) * deg_r(y)⁻¹ dμ(y)`
(`eqn:def:kdiff`). -/
def leftDegree {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x : Z) : ℝ :=
  ∫ y, gaussianKernel δ₂ x y * (rightDegree μ δ₂ y)⁻¹ ∂μ

/-- Definitional unfolding of `leftDegree`. -/
theorem leftDegree_def {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x : Z) :
    leftDegree μ δ₂ x = ∫ y, gaussianKernel δ₂ x y * (rightDegree μ δ₂ y)⁻¹ ∂μ := by
  rfl

/-- Pointwise evaluation of `leftDegree`. -/
@[simp, grind =]
theorem leftDegree_apply {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x : Z) :
    leftDegree μ δ₂ x = ∫ y, gaussianKernel δ₂ x y * (rightDegree μ δ₂ y)⁻¹ ∂μ := by
  rfl

/-- Nonnegativity of `leftDegree`. -/
theorem leftDegree_nonneg {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x : Z) :
    0 ≤ leftDegree μ δ₂ x :=
  integral_nonneg fun y ↦
    mul_nonneg (gaussianKernel_pos δ₂ x y).le (inv_nonneg.mpr (rightDegree_nonneg μ δ₂ y))

/-- Strict positivity of `leftDegree` on a compact pseudometric space for `0 < δ₂` against a
Borel probability measure. -/
theorem leftDegree_pos {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂) (x : Z) :
    0 < leftDegree μ δ₂ x := by
  have hcont_inv : Continuous (fun y ↦ (rightDegree μ δ₂ y)⁻¹) :=
    (continuous_rightDegree μ hδ₂.le).inv₀ fun y ↦ (rightDegree_pos μ hδ₂ y).ne'
  have hcont_int : Continuous (fun y ↦ gaussianKernel δ₂ x y * (rightDegree μ δ₂ y)⁻¹) :=
    ((continuous_gaussianKernel δ₂).comp (continuous_const.prodMk continuous_id)).mul hcont_inv
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_int.continuousOn
  have hint : Integrable (fun y ↦ gaussianKernel δ₂ x y * (rightDegree μ δ₂ y)⁻¹) μ :=
    Integrable.of_bound hcont_int.aestronglyMeasurable C (.of_forall fun y ↦ hC y (mem_univ y))
  have hnonneg : 0 ≤ fun y ↦ gaussianKernel δ₂ x y * (rightDegree μ δ₂ y)⁻¹ := fun y ↦
    mul_nonneg (gaussianKernel_pos δ₂ x y).le (inv_nonneg.mpr (rightDegree_nonneg μ δ₂ y))
  rw [leftDegree_apply, integral_pos_iff_support_of_nonneg hnonneg hint]
  have hsupp : Function.support (fun y ↦ gaussianKernel δ₂ x y * (rightDegree μ δ₂ y)⁻¹) =
    univ := by
    ext y
    simp only [Function.mem_support, ne_eq, mul_eq_zero, inv_eq_zero, not_or, mem_univ, iff_true]
    exact ⟨(gaussianKernel_pos δ₂ x y).ne', (rightDegree_pos μ hδ₂ y).ne'⟩
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Coifman–Lafon diffusion kernel `k_{diff, δ₂}^μ(x, y) := k_{Gauss, δ₂}(x, y) /
(deg_l(x) * deg_r(y))` (`eqn:def:kdiff`). -/
def diffusionKernel {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x y : Z) : ℝ :=
  gaussianKernel δ₂ x y / (leftDegree μ δ₂ x * rightDegree μ δ₂ y)

/-- Definitional unfolding of `diffusionKernel`. -/
theorem diffusionKernel_def {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x y : Z) :
    diffusionKernel μ δ₂ x y =
      gaussianKernel δ₂ x y / (leftDegree μ δ₂ x * rightDegree μ δ₂ y) := by
  rfl

/-- Pointwise evaluation of `diffusionKernel`. -/
@[simp, grind =]
theorem diffusionKernel_apply {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x y : Z) :
    diffusionKernel μ δ₂ x y =
      gaussianKernel δ₂ x y / (leftDegree μ δ₂ x * rightDegree μ δ₂ y) := by
  rfl

/-- Nonnegativity of `diffusionKernel`. -/
theorem diffusionKernel_nonneg {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x y : Z) :
    0 ≤ diffusionKernel μ δ₂ x y :=
  div_nonneg (gaussianKernel_pos δ₂ x y).le
    (mul_nonneg (leftDegree_nonneg μ δ₂ x) (rightDegree_nonneg μ δ₂ y))

/-- Row-stochasticity `∫ y, k_{diff, δ₂}^μ(x, y) dμ(y) = 1` on a compact pseudometric space. -/
theorem integral_diffusionKernel_eq_one {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂) (x : Z) :
    ∫ y, diffusionKernel μ δ₂ x y ∂μ = 1 := by
  have heq : (fun y ↦ diffusionKernel μ δ₂ x y) =
      fun y ↦ (gaussianKernel δ₂ x y * (rightDegree μ δ₂ y)⁻¹) * (leftDegree μ δ₂ x)⁻¹ := by
    ext y
    simp only [diffusionKernel_apply, div_eq_mul_inv, mul_inv]
    ring
  rw [heq, integral_mul_const, ← leftDegree_def]
  exact mul_inv_cancel₀ (leftDegree_pos μ hδ₂ x).ne'

/-- Similarity weight `ρ(z) := √(deg_l(z)) / √(deg_r(z))` (`eqn:symm`). -/
def symmWeight {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (z : Z) : ℝ :=
  Real.sqrt (leftDegree μ δ₂ z) / Real.sqrt (rightDegree μ δ₂ z)

/-- Definitional unfolding of `symmWeight`. -/
theorem symmWeight_def {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (z : Z) :
    symmWeight μ δ₂ z = Real.sqrt (leftDegree μ δ₂ z) / Real.sqrt (rightDegree μ δ₂ z) := by
  rfl

/-- Pointwise evaluation of `symmWeight`. -/
@[simp, grind =]
theorem symmWeight_apply {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (z : Z) :
    symmWeight μ δ₂ z = Real.sqrt (leftDegree μ δ₂ z) / Real.sqrt (rightDegree μ δ₂ z) := by
  rfl

/-- Nonnegativity of `symmWeight`. -/
theorem symmWeight_nonneg {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (z : Z) :
    0 ≤ symmWeight μ δ₂ z :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Strict positivity of `symmWeight` where both degrees are positive. -/
theorem symmWeight_pos_of_degrees_pos {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    {μ : Measure Z} {δ₂ : ℝ} {z : Z}
    (hr : 0 < rightDegree μ δ₂ z) (hl : 0 < leftDegree μ δ₂ z) :
    0 < symmWeight μ δ₂ z :=
  div_pos (Real.sqrt_pos.mpr hl) (Real.sqrt_pos.mpr hr)

/-- Strict positivity of `symmWeight` on a compact pseudometric space for `0 < δ₂` against a
Borel probability measure. -/
theorem symmWeight_pos {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂) (z : Z) :
    0 < symmWeight μ δ₂ z :=
  symmWeight_pos_of_degrees_pos (rightDegree_pos μ hδ₂ z) (leftDegree_pos μ hδ₂ z)

/-- Symmetrized diffusion kernel
`k̃_{diff, δ₂}^μ(x, y) := k_{Gauss, δ₂}(x, y) / √(deg_r(x) deg_r(y) deg_l(x) deg_l(y))`
(`eqn:symm`). -/
def symmDiffusionKernel {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x y : Z) : ℝ :=
  gaussianKernel δ₂ x y /
    Real.sqrt (rightDegree μ δ₂ x * rightDegree μ δ₂ y *
      leftDegree μ δ₂ x * leftDegree μ δ₂ y)

/-- Definitional unfolding of `symmDiffusionKernel`. -/
theorem symmDiffusionKernel_def {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x y : Z) :
    symmDiffusionKernel μ δ₂ x y =
      gaussianKernel δ₂ x y /
        Real.sqrt (rightDegree μ δ₂ x * rightDegree μ δ₂ y *
          leftDegree μ δ₂ x * leftDegree μ δ₂ y) := by
  rfl

/-- Pointwise evaluation of `symmDiffusionKernel`. -/
@[simp, grind =]
theorem symmDiffusionKernel_apply {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x y : Z) :
    symmDiffusionKernel μ δ₂ x y =
      gaussianKernel δ₂ x y /
        Real.sqrt (rightDegree μ δ₂ x * rightDegree μ δ₂ y *
          leftDegree μ δ₂ x * leftDegree μ δ₂ y) := by
  rfl

/-- Symmetry of `symmDiffusionKernel`. -/
theorem symmDiffusionKernel_symm {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (δ₂ : ℝ) (x y : Z) :
    symmDiffusionKernel μ δ₂ x y = symmDiffusionKernel μ δ₂ y x := by
  simp only [symmDiffusionKernel_apply, gaussianKernel_symm]
  congr 2
  ring

/-- Similarity conjugation identity `ρ(x) k_{diff}(x, y) ρ(y)⁻¹ = k̃_{diff}(x, y)` (`eqn:symm`). -/
theorem symmWeight_mul_diffusionKernel_mul_inv {Z : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] (μ : Measure Z) (δ₂ : ℝ) {x y : Z}
    (hrx : 0 < rightDegree μ δ₂ x) (hry : 0 < rightDegree μ δ₂ y)
    (hlx : 0 < leftDegree μ δ₂ x) (hly : 0 < leftDegree μ δ₂ y) :
    symmWeight μ δ₂ x * diffusionKernel μ δ₂ x y * (symmWeight μ δ₂ y)⁻¹ =
      symmDiffusionKernel μ δ₂ x y := by
  simp only [symmWeight_apply, diffusionKernel_apply, symmDiffusionKernel_apply]
  have hsqrt : Real.sqrt (rightDegree μ δ₂ x * rightDegree μ δ₂ y *
      leftDegree μ δ₂ x * leftDegree μ δ₂ y) =
      Real.sqrt (rightDegree μ δ₂ x) * Real.sqrt (rightDegree μ δ₂ y) *
        Real.sqrt (leftDegree μ δ₂ x) * Real.sqrt (leftDegree μ δ₂ y) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hrx.le]
  rw [hsqrt]
  have hslx : Real.sqrt (leftDegree μ δ₂ x) ^ 2 = leftDegree μ δ₂ x := Real.sq_sqrt hlx.le
  have hsry : Real.sqrt (rightDegree μ δ₂ y) ^ 2 = rightDegree μ δ₂ y := Real.sq_sqrt hry.le
  have h1 : Real.sqrt (leftDegree μ δ₂ x) ≠ 0 := (Real.sqrt_pos.mpr hlx).ne'
  have h2 : Real.sqrt (rightDegree μ δ₂ x) ≠ 0 := (Real.sqrt_pos.mpr hrx).ne'
  have h3 : Real.sqrt (leftDegree μ δ₂ y) ≠ 0 := (Real.sqrt_pos.mpr hly).ne'
  have h4 : Real.sqrt (rightDegree μ δ₂ y) ≠ 0 := (Real.sqrt_pos.mpr hry).ne'
  calc
    Real.sqrt (leftDegree μ δ₂ x) / Real.sqrt (rightDegree μ δ₂ x) *
        (gaussianKernel δ₂ x y / (leftDegree μ δ₂ x * rightDegree μ δ₂ y)) *
        (Real.sqrt (leftDegree μ δ₂ y) / Real.sqrt (rightDegree μ δ₂ y))⁻¹
      = Real.sqrt (leftDegree μ δ₂ x) / Real.sqrt (rightDegree μ δ₂ x) *
          (gaussianKernel δ₂ x y /
            (Real.sqrt (leftDegree μ δ₂ x) ^ 2 * Real.sqrt (rightDegree μ δ₂ y) ^ 2)) *
          (Real.sqrt (rightDegree μ δ₂ y) / Real.sqrt (leftDegree μ δ₂ y)) := by
          rw [hslx, hsry, inv_div]
    _ = gaussianKernel δ₂ x y /
          (Real.sqrt (rightDegree μ δ₂ x) * Real.sqrt (rightDegree μ δ₂ y) *
            Real.sqrt (leftDegree μ δ₂ x) * Real.sqrt (leftDegree μ δ₂ y)) := by
          field_simp

/-- Rearranged similarity identity `k_{diff}(x, y) ρ(y)⁻¹ = ρ(x)⁻¹ k̃_{diff}(x, y)`. -/
theorem diffusionKernel_mul_inv_symmWeight {Z : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] (μ : Measure Z) (δ₂ : ℝ) {x y : Z}
    (hrx : 0 < rightDegree μ δ₂ x) (hry : 0 < rightDegree μ δ₂ y)
    (hlx : 0 < leftDegree μ δ₂ x) (hly : 0 < leftDegree μ δ₂ y) :
    diffusionKernel μ δ₂ x y * (symmWeight μ δ₂ y)⁻¹ =
      (symmWeight μ δ₂ x)⁻¹ * symmDiffusionKernel μ δ₂ x y := by
  have h := symmWeight_mul_diffusionKernel_mul_inv μ δ₂ hrx hry hlx hly
  have hwx : symmWeight μ δ₂ x ≠ 0 := (symmWeight_pos_of_degrees_pos hrx hlx).ne'
  calc
    diffusionKernel μ δ₂ x y * (symmWeight μ δ₂ y)⁻¹
      = (symmWeight μ δ₂ x)⁻¹ *
          (symmWeight μ δ₂ x * diffusionKernel μ δ₂ x y * (symmWeight μ δ₂ y)⁻¹) := by
          field_simp
    _ = (symmWeight μ δ₂ x)⁻¹ * symmDiffusionKernel μ δ₂ x y := by
          rw [h]

private theorem isStrictlyPosDef_diag_congr {Ω : Type*} {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDef K) {w : Ω → ℝ} (hw : ∀ x, 0 < w x) :
    Matrix.IsStrictlyPosDef (fun x y ↦ w x * K x y * w y) := by
  rw [Matrix.isStrictlyPosDef_iff_sum_pos] at hK ⊢
  refine ⟨fun x y ↦ ?_, fun n x hx c hc ↦ ?_⟩
  · simp only [starRingEnd_apply, star_trivial] at hK ⊢
    rw [hK.1 x y]
    ring
  · let c' : Fin n → ℝ := fun i ↦ w (x i) * c i
    have hc' : c' ≠ 0 := by
      intro hzero
      apply hc
      ext i
      have hi : w (x i) * c i = 0 := congrFun hzero i
      exact (mul_eq_zero.mp hi).resolve_left (hw (x i)).ne'
    have hsum : (∑ i, ∑ j, starRingEnd ℝ (c i) * (w (x i) * K (x i) (x j) * w (x j)) * c j) =
        ∑ i, ∑ j, starRingEnd ℝ (c' i) * K (x i) (x j) * c' j := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [c', starRingEnd_apply, star_trivial]
      ring
    rw [hsum]
    exact hK.2 n x hx c' hc'

/-- Strict positive definiteness of `symmDiffusionKernel μ δ₂` on any subset `S : Set E` where
`rightDegree` and `leftDegree` are strictly positive everywhere. -/
theorem isStrictlyPosDef_symmDiffusionKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} [MeasurableSpace S] (μ : Measure S)
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂)
    (hr : ∀ x : S, 0 < rightDegree μ δ₂ x) (hl : ∀ x : S, 0 < leftDegree μ δ₂ x) :
    Matrix.IsStrictlyPosDef (symmDiffusionKernel μ δ₂) := by
  let w : S → ℝ := fun x ↦ (Real.sqrt (rightDegree μ δ₂ x * leftDegree μ δ₂ x))⁻¹
  have hw : ∀ x : S, 0 < w x := fun x ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (hr x) (hl x)))
  have heq : symmDiffusionKernel μ δ₂ =
      fun x y : S ↦ w x * gaussianKernel δ₂ (x : E) (y : E) * w y := by
    ext x y
    simp only [symmDiffusionKernel_apply, w]
    have hprod : rightDegree μ δ₂ x * rightDegree μ δ₂ y *
        leftDegree μ δ₂ x * leftDegree μ δ₂ y =
        (rightDegree μ δ₂ x * leftDegree μ δ₂ x) *
          (rightDegree μ δ₂ y * leftDegree μ δ₂ y) := by
      ring
    rw [hprod, Real.sqrt_mul (mul_pos (hr x) (hl x)).le]
    have hdist : dist x y = dist (x : E) (y : E) := rfl
    rw [gaussianKernel_apply, gaussianKernel_apply, hdist]
    ring
  rw [heq]
  exact isStrictlyPosDef_diag_congr (isStrictlyPosDef_gaussianKernel_subtype hδ₂ S) hw

/-- Strict positive definiteness of `symmDiffusionKernel μ δ₂` on any compact subset `S : Set E`
against a Borel probability measure for `0 < δ₂`. -/
theorem isStrictlyPosDef_symmDiffusionKernel_of_compact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} (hS : IsCompact S) [MeasurableSpace S]
    [OpensMeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂) :
    Matrix.IsStrictlyPosDef (symmDiffusionKernel μ δ₂) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  exact isStrictlyPosDef_symmDiffusionKernel μ hδ₂
    (rightDegree_pos μ hδ₂) (leftDegree_pos μ hδ₂)

/-! ### Repaired Operator and Range Identity (`M_{ρ⁻¹}`) vs. Literal `M_ρ` Counterexample -/

/-- Repaired operator intertwining identity
`K_diff (ρ⁻¹ * ψ) x = ρ(x)⁻¹ * K̃_diff ψ x` (`main.tex:754` repair). -/
theorem diffusionKernel_integral_mul_inv_symmWeight {Z : Type*} [PseudoMetricSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {δ₂ : ℝ} (hδ₂ : 0 < δ₂)
    (ψ : Z → ℝ) (x : Z) :
    ∫ y, diffusionKernel μ δ₂ x y * ((symmWeight μ δ₂ y)⁻¹ * ψ y) ∂μ =
      (symmWeight μ δ₂ x)⁻¹ * ∫ y, symmDiffusionKernel μ δ₂ x y * ψ y ∂μ := by
  have heq : (fun y ↦ diffusionKernel μ δ₂ x y * ((symmWeight μ δ₂ y)⁻¹ * ψ y)) =
      fun y ↦ (symmWeight μ δ₂ x)⁻¹ * (symmDiffusionKernel μ δ₂ x y * ψ y) := by
    ext y
    rw [← mul_assoc, diffusionKernel_mul_inv_symmWeight μ δ₂
      (rightDegree_pos μ hδ₂ x) (rightDegree_pos μ hδ₂ y)
      (leftDegree_pos μ hδ₂ x) (leftDegree_pos μ hδ₂ y), mul_assoc]
  rw [heq, integral_const_mul]

/-- Repaired range equality `ran K_diff = ran (M_{ρ⁻¹} ∘ K̃_diff)` (`main.tex:754` repair). -/
theorem range_diffusionKernel_eq_inv_symmWeight {Z : Type*} [PseudoMetricSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {δ₂ : ℝ} (hδ₂ : 0 < δ₂) :
    Set.range (fun (φ : Z → ℝ) (x : Z) ↦ ∫ y, diffusionKernel μ δ₂ x y * φ y ∂μ) =
      Set.range (fun (ψ : Z → ℝ) (x : Z) ↦
        (symmWeight μ δ₂ x)⁻¹ * ∫ y, symmDiffusionKernel μ δ₂ x y * ψ y ∂μ) := by
  ext g
  simp only [mem_range]
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨fun y ↦ symmWeight μ δ₂ y * φ y, ?_⟩
    ext x
    have h := diffusionKernel_integral_mul_inv_symmWeight μ hδ₂
      (fun y ↦ symmWeight μ δ₂ y * φ y) x
    have hφ : (fun y ↦ diffusionKernel μ δ₂ x y *
        ((symmWeight μ δ₂ y)⁻¹ * (symmWeight μ δ₂ y * φ y))) =
        fun y ↦ diffusionKernel μ δ₂ x y * φ y := by
      ext y
      rw [inv_mul_cancel_left₀ (symmWeight_pos μ hδ₂ y).ne' (φ y)]
    rw [hφ] at h
    exact h.symm
  · rintro ⟨ψ, rfl⟩
    refine ⟨fun y ↦ (symmWeight μ δ₂ y)⁻¹ * ψ y, ?_⟩
    ext x
    exact diffusionKernel_integral_mul_inv_symmWeight μ hδ₂ ψ x

/-- Subtype version of the repaired range equality `ran K_diff = ran (M_{ρ⁻¹} ∘ K̃_diff)` on any
compact subset `S : Set E`. -/
theorem range_diffusionKernel_subtype_eq_inv_symmWeight {E : Type*} [PseudoMetricSpace E]
    {S : Set E} (hS : IsCompact S) [MeasurableSpace S]
    [OpensMeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂) :
    Set.range (fun (φ : S → ℝ) (x : S) ↦ ∫ y, diffusionKernel μ δ₂ x y * φ y ∂μ) =
      Set.range (fun (ψ : S → ℝ) (x : S) ↦
        (symmWeight μ δ₂ x)⁻¹ * ∫ y, symmDiffusionKernel μ δ₂ x y * ψ y ∂μ) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  exact range_diffusionKernel_eq_inv_symmWeight μ hδ₂

private def cxP0 : unitSquare :=
  ⟨0, mem_unitSquare_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩

private def cxP1 : unitSquare :=
  ⟨WithLp.toLp 2 ![1, 0],
    toLp_fin2_mem_unitSquare ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩⟩

private def cxP2 : unitSquare :=
  ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0],
    toLp_fin2_mem_unitSquare ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_le_one⟩⟩

private def cxMeasure : Measure unitSquare :=
  (2 / 3 : ℝ≥0∞) • Measure.dirac cxP0 + (1 / 3 : ℝ≥0∞) • Measure.dirac cxP1

private instance instIsProbabilityMeasureCxMeasure : IsProbabilityMeasure cxMeasure := by
  refine ⟨?_⟩
  simp only [cxMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one, div_eq_mul_inv]
  rw [← add_mul, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private theorem integral_cxMeasure (g : unitSquare → ℝ) :
    ∫ y, g y ∂cxMeasure = (2 / 3 : ℝ) * g cxP0 + (1 / 3 : ℝ) * g cxP1 := by
  have h0 : Integrable g ((2 / 3 : ℝ≥0∞) • Measure.dirac cxP0) :=
    (integrable_dirac (by simp)).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have h1 : Integrable g ((1 / 3 : ℝ≥0∞) • Measure.dirac cxP1) :=
    (integrable_dirac (by simp)).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  rw [cxMeasure, integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
  norm_num

private theorem dist_sq_cxP0_cxP1 : dist cxP0 cxP1 ^ 2 = 1 := by
  change ‖(cxP0 : EuclideanSpace ℝ (Fin 2)) - (cxP1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [cxP0, cxP1]

private theorem dist_sq_cxP2_cxP0 : dist cxP2 cxP0 ^ 2 = 1 / 4 := by
  change ‖(cxP2 : EuclideanSpace ℝ (Fin 2)) - (cxP0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 / 4
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [cxP2, cxP0]
  norm_num

private theorem dist_sq_cxP2_cxP1 : dist cxP2 cxP1 ^ 2 = 1 / 4 := by
  change ‖(cxP2 : EuclideanSpace ℝ (Fin 2)) - (cxP1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 / 4
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [cxP2, cxP1]
  norm_num

private theorem gaussianKernel_cxP0_cxP1 :
    gaussianKernel 1 cxP0 cxP1 = Real.exp (-1) := by
  rw [gaussianKernel_apply, dist_sq_cxP0_cxP1]
  ring_nf

private theorem gaussianKernel_cxP1_cxP0 :
    gaussianKernel 1 cxP1 cxP0 = Real.exp (-1) := by
  rw [gaussianKernel_symm, gaussianKernel_cxP0_cxP1]

private theorem gaussianKernel_cxP2_cxP0 :
    gaussianKernel 1 cxP2 cxP0 = Real.exp (-(1 / 4 : ℝ)) := by
  rw [gaussianKernel_apply, dist_sq_cxP2_cxP0]
  ring_nf

private theorem gaussianKernel_cxP2_cxP1 :
    gaussianKernel 1 cxP2 cxP1 = Real.exp (-(1 / 4 : ℝ)) := by
  rw [gaussianKernel_apply, dist_sq_cxP2_cxP1]
  ring_nf

private theorem rightDegree_cxP0 :
    rightDegree cxMeasure 1 cxP0 = (2 + Real.exp (-1)) / 3 := by
  rw [rightDegree_apply, integral_cxMeasure, gaussianKernel_self, gaussianKernel_cxP0_cxP1]
  ring

private theorem rightDegree_cxP1 :
    rightDegree cxMeasure 1 cxP1 = (2 * Real.exp (-1) + 1) / 3 := by
  rw [rightDegree_apply, integral_cxMeasure, gaussianKernel_cxP1_cxP0, gaussianKernel_self]
  ring

private theorem rightDegree_cxP2 :
    rightDegree cxMeasure 1 cxP2 = Real.exp (-(1 / 4 : ℝ)) := by
  rw [rightDegree_apply, integral_cxMeasure, gaussianKernel_cxP2_cxP0, gaussianKernel_cxP2_cxP1]
  ring

private theorem leftDegree_cxP0 :
    leftDegree cxMeasure 1 cxP0 =
      (Real.exp (-1) ^ 2 + 6 * Real.exp (-1) + 2) /
        ((2 + Real.exp (-1)) * (2 * Real.exp (-1) + 1)) := by
  rw [leftDegree_apply, integral_cxMeasure, gaussianKernel_self, gaussianKernel_cxP0_cxP1,
    rightDegree_cxP0, rightDegree_cxP1]
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  field_simp
  ring

private theorem leftDegree_cxP1 :
    leftDegree cxMeasure 1 cxP1 =
      (4 * Real.exp (-1) ^ 2 + 3 * Real.exp (-1) + 2) /
        ((2 + Real.exp (-1)) * (2 * Real.exp (-1) + 1)) := by
  rw [leftDegree_apply, integral_cxMeasure, gaussianKernel_cxP1_cxP0, gaussianKernel_self,
    rightDegree_cxP0, rightDegree_cxP1]
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  field_simp
  ring

private theorem leftDegree_cxP2 :
    leftDegree cxMeasure 1 cxP2 =
      Real.exp (-(1 / 4 : ℝ)) * (5 * Real.exp (-1) + 4) /
        ((2 + Real.exp (-1)) * (2 * Real.exp (-1) + 1)) := by
  rw [leftDegree_apply, integral_cxMeasure, gaussianKernel_cxP2_cxP0, gaussianKernel_cxP2_cxP1,
    rightDegree_cxP0, rightDegree_cxP1]
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  field_simp
  ring

/-- Counterexample on `[0, 1]²` (`unitSquare`) refuting the literal range equality
`ran K_diff = ran (M_ρ ∘ K̃_diff)` stated in `main.tex:754`. -/
theorem not_range_diffusionKernel_eq_symmWeight_main_tex_754 :
    let p₀ : unitSquare :=
      ⟨0, mem_unitSquare_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
    let p₁ : unitSquare :=
      ⟨WithLp.toLp 2 ![1, 0],
        toLp_fin2_mem_unitSquare ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩⟩
    let μ : Measure unitSquare :=
      (2 / 3 : ℝ≥0∞) • Measure.dirac p₀ + (1 / 3 : ℝ≥0∞) • Measure.dirac p₁
    IsProbabilityMeasure μ ∧
      Set.range (fun (φ : unitSquare → ℝ) (x : unitSquare) ↦
          ∫ y, diffusionKernel μ 1 x y * φ y ∂μ) ≠
        Set.range (fun (ψ : unitSquare → ℝ) (x : unitSquare) ↦
          symmWeight μ 1 x * ∫ y, symmDiffusionKernel μ 1 x y * ψ y ∂μ) := by
  dsimp only
  change IsProbabilityMeasure cxMeasure ∧
    Set.range (fun (φ : unitSquare → ℝ) (x : unitSquare) ↦
        ∫ y, diffusionKernel cxMeasure 1 x y * φ y ∂cxMeasure) ≠
      Set.range (fun (ψ : unitSquare → ℝ) (x : unitSquare) ↦
        symmWeight cxMeasure 1 x * ∫ y, symmDiffusionKernel cxMeasure 1 x y * ψ y ∂cxMeasure)
  refine ⟨inferInstance, fun hrange ↦ ?_⟩
  let φ₀ : unitSquare → ℝ := fun y ↦ if y = cxP0 then (3 / 2 : ℝ) else 0
  have hp01 : cxP0 ≠ cxP1 := by
    intro h
    have h0 : (cxP0 : EuclideanSpace ℝ (Fin 2)) 0 = (cxP1 : EuclideanSpace ℝ (Fin 2)) 0 :=
      congrArg (fun u : unitSquare ↦ u.1 0) h
    simp [cxP0, cxP1] at h0
  have hmem : (fun x ↦ diffusionKernel cxMeasure 1 x cxP0) ∈
      Set.range (fun (φ : unitSquare → ℝ) (x : unitSquare) ↦
        ∫ y, diffusionKernel cxMeasure 1 x y * φ y ∂cxMeasure) := by
    refine ⟨φ₀, ?_⟩
    ext x
    dsimp only
    rw [integral_cxMeasure]
    simp [φ₀, hp01.symm]
    ring
  rw [hrange] at hmem
  rcases hmem with ⟨ψ, hψ⟩
  generalize hγ :
    (2 / 3 : ℝ) * (symmWeight cxMeasure 1 cxP0)⁻¹ * ψ cxP0 / rightDegree cxMeasure 1 cxP0 = γ
  generalize hδ :
    (1 / 3 : ℝ) * (symmWeight cxMeasure 1 cxP1)⁻¹ * ψ cxP1 / rightDegree cxMeasure 1 cxP1 = δ
  have hpoint : ∀ x : unitSquare,
      gaussianKernel 1 x cxP0 * rightDegree cxMeasure 1 x =
        rightDegree cxMeasure 1 cxP0 * leftDegree cxMeasure 1 x *
          (γ * gaussianKernel 1 x cxP0 + δ * gaussianKernel 1 x cxP1) := by
    intro x
    have hx := congrFun hψ x
    dsimp only at hx
    rw [integral_cxMeasure] at hx
    have hsymm0 : symmDiffusionKernel cxMeasure 1 x cxP0 =
        symmWeight cxMeasure 1 x * diffusionKernel cxMeasure 1 x cxP0 *
          (symmWeight cxMeasure 1 cxP0)⁻¹ :=
      (symmWeight_mul_diffusionKernel_mul_inv cxMeasure 1
        (rightDegree_pos cxMeasure one_pos x) (rightDegree_pos cxMeasure one_pos cxP0)
        (leftDegree_pos cxMeasure one_pos x) (leftDegree_pos cxMeasure one_pos cxP0)).symm
    have hsymm1 : symmDiffusionKernel cxMeasure 1 x cxP1 =
        symmWeight cxMeasure 1 x * diffusionKernel cxMeasure 1 x cxP1 *
          (symmWeight cxMeasure 1 cxP1)⁻¹ :=
      (symmWeight_mul_diffusionKernel_mul_inv cxMeasure 1
        (rightDegree_pos cxMeasure one_pos x) (rightDegree_pos cxMeasure one_pos cxP1)
        (leftDegree_pos cxMeasure one_pos x) (leftDegree_pos cxMeasure one_pos cxP1)).symm
    rw [hsymm0, hsymm1] at hx
    have hwx : symmWeight cxMeasure 1 x ≠ 0 :=
      (symmWeight_pos cxMeasure one_pos x).ne'
    have hsq : symmWeight cxMeasure 1 x ^ 2 =
        leftDegree cxMeasure 1 x / rightDegree cxMeasure 1 x := by
      rw [symmWeight_apply, div_pow,
        Real.sq_sqrt (leftDegree_pos cxMeasure one_pos x).le,
        Real.sq_sqrt (rightDegree_pos cxMeasure one_pos x).le]
    have hhrx : rightDegree cxMeasure 1 x ≠ 0 := (rightDegree_pos cxMeasure one_pos x).ne'
    have hhlx : leftDegree cxMeasure 1 x ≠ 0 := (leftDegree_pos cxMeasure one_pos x).ne'
    have hhr0 : rightDegree cxMeasure 1 cxP0 ≠ 0 := (rightDegree_pos cxMeasure one_pos cxP0).ne'
    have hcomb : symmWeight cxMeasure 1 x *
        ((2 / 3 : ℝ) * (symmWeight cxMeasure 1 x * diffusionKernel cxMeasure 1 x cxP0 *
          (symmWeight cxMeasure 1 cxP0)⁻¹ * ψ cxP0) +
        (1 / 3 : ℝ) * (symmWeight cxMeasure 1 x * diffusionKernel cxMeasure 1 x cxP1 *
          (symmWeight cxMeasure 1 cxP1)⁻¹ * ψ cxP1)) =
        symmWeight cxMeasure 1 x ^ 2 *
          (γ * gaussianKernel 1 x cxP0 + δ * gaussianKernel 1 x cxP1) /
          leftDegree cxMeasure 1 x := by
      rw [← hγ, ← hδ]
      simp only [diffusionKernel_apply]
      ring
    rw [hcomb, hsq, diffusionKernel_apply] at hx
    field_simp at hx
    linear_combination -hx
  set e : ℝ := Real.exp (-1)
  have he_pos : 0 < e := Real.exp_pos (-1)
  have he_lt_one : e < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hp0 := hpoint cxP0
  rw [gaussianKernel_self, gaussianKernel_cxP0_cxP1, rightDegree_cxP0, leftDegree_cxP0] at hp0
  change 1 * ((2 + e) / 3) =
    (2 + e) / 3 * ((e ^ 2 + 6 * e + 2) / ((2 + e) * (2 * e + 1))) * (γ * 1 + δ * e) at hp0
  have heq1 : (e ^ 2 + 6 * e + 2) * (γ + e * δ) = (2 + e) * (2 * e + 1) := by
    field_simp at hp0
    linarith
  have hp1 := hpoint cxP1
  rw [gaussianKernel_cxP1_cxP0, gaussianKernel_self,
    rightDegree_cxP0, rightDegree_cxP1, leftDegree_cxP1] at hp1
  change e * ((2 * e + 1) / 3) =
    (2 + e) / 3 * ((4 * e ^ 2 + 3 * e + 2) / ((2 + e) * (2 * e + 1))) * (γ * e + δ * 1) at hp1
  have heq2 : (4 * e ^ 2 + 3 * e + 2) * (e * γ + δ) = e * (2 * e + 1) ^ 2 := by
    field_simp at hp1
    linarith
  have hp2 := hpoint cxP2
  rw [gaussianKernel_cxP2_cxP0, gaussianKernel_cxP2_cxP1,
    rightDegree_cxP0, rightDegree_cxP2, leftDegree_cxP2] at hp2
  set s : ℝ := Real.exp (-(1 / 4 : ℝ))
  change s * s =
    (2 + e) / 3 * (s * (5 * e + 4) / ((2 + e) * (2 * e + 1))) * (γ * s + δ * s) at hp2
  have heq3 : (5 * e + 4) * (γ + δ) = 3 * (2 * e + 1) := by
    field_simp at hp2
    have hp2' : s ^ 2 * (3 * (2 * e + 1)) = s ^ 2 * ((e * 5 + 4) * (γ + δ)) := by
      linear_combination hp2
    have hcancel := mul_left_cancel₀ (pow_ne_zero 2 (Real.exp_ne_zero _)) hp2'
    linarith
  have hsum_gd : (1 + e) * (γ + δ) = (γ + e * δ) + (e * γ + δ) := by ring
  have hcomb_poly :
      (e ^ 2 + 6 * e + 2) * (4 * e ^ 2 + 3 * e + 2) *
          ((5 * e + 4) * ((1 + e) * (γ + δ)) -
            (5 * e + 4) * ((γ + e * δ) + (e * γ + δ))) = 0 := by
    rw [hsum_gd, sub_self, mul_zero]
  have hpoly : 4 + 2 * e - 16 * e ^ 2 + 16 * e ^ 4 - 2 * e ^ 5 - 4 * e ^ 6 = 0 := by
    linear_combination
      -hcomb_poly -
      (5 * e + 4) * (4 * e ^ 2 + 3 * e + 2) * heq1 -
      (5 * e + 4) * (e ^ 2 + 6 * e + 2) * heq2 +
      (1 + e) * (e ^ 2 + 6 * e + 2) * (4 * e ^ 2 + 3 * e + 2) * heq3
  have he_le_half : e ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : e = (Real.exp 1)⁻¹ := Real.exp_neg 1
    rw [h2, one_div]
    exact inv_anti₀ (by norm_num) h1
  have he2 : 0 < e ^ 2 := sq_pos_of_pos he_pos
  have he4 : 0 < e ^ 4 := pow_pos he_pos 4
  have he2_le : e ^ 2 ≤ 1 / 4 := by nlinarith
  have he4_le : e ^ 4 ≤ 1 / 16 := by nlinarith
  have he5_le : e ^ 5 ≤ 1 / 32 := by nlinarith
  have hterm1 : 0 ≤ 4 - 16 * e ^ 2 := by linarith
  have hterm2 : 0 < 2 * e - 2 * e ^ 5 - 4 * e ^ 6 := by nlinarith
  linarith

end Papers.arxiv_2505_21546
