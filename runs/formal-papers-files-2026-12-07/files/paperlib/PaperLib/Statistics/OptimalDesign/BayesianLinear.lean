module

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Bayesian Linear-Gaussian Optimal Experimental Design

Bayesian optimal experimental design for linear-Gaussian inverse problems $y = K c + \varepsilon$
with prior $c \sim \mathcal{N}(m_0, \Gamma_0)$ and independent noise
$\varepsilon \sim \mathcal{N}(0, \Gamma_{\mathrm{n}})$ (Chaloner–Verdinelli 1995; Alexanderian,
Gloor, and Ghattas 2016), reusing `PaperLib.Probability.Filtering.KalmanRecursion`,
`PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian`, and
`PaperLib.Analysis.Matrix.LogDet`.

## Main declarations

* `ProbabilityTheory.bayesLinearPostCov`, `ProbabilityTheory.bayesLinearPostMean`,
  `ProbabilityTheory.bayesLinearPostMeanEuclid`,
  `ProbabilityTheory.bayesLinearPostCov_eq_kalmanMeasUpdateCov`,
  `ProbabilityTheory.bayesLinearPostCov_eq_inv_precision`,
  `ProbabilityTheory.inv_bayesLinearPostCov_eq_precision`,
  `ProbabilityTheory.bayesLinearPostMean_eq_mulVec_precision`.
* `ProbabilityTheory.stackedObsMatrix`, `ProbabilityTheory.blockDiagNoiseCov`,
  `ProbabilityTheory.stackedObsVec`, `ProbabilityTheory.seqBayesLinearPostCov`,
  `ProbabilityTheory.seqBayesLinearPostMean`, `ProbabilityTheory.seqBayesLinearPostCov_eq_stacked`,
  `ProbabilityTheory.seqBayesLinearPostMean_eq_stacked`.
* `ProbabilityTheory.bayesLinear_neg_log_joint_completion_of_squares`,
  `ProbabilityTheory.withDensity_multivariateGaussian_bayesLinear_eq_smul`,
  `ProbabilityTheory.inv_univ_smul_withDensity_multivariateGaussian_bayesLinear`.
* `ProbabilityTheory.bayesAOptCriterion`, `ProbabilityTheory.bayesDOptCriterion`,
  `ProbabilityTheory.bayesExpectedInfoGain`,
  `ProbabilityTheory.integral_norm_sq_bayesLinearPostMeanEuclid_eq_bayesAOptCriterion`,
  `ProbabilityTheory.integral_toReal_klDiv_bayesLinearPost_eq_bayesExpectedInfoGain`.
* `ProbabilityTheory.contDiff_bayesLinearPostCov`,
  `ProbabilityTheory.contDiff_bayesAOptCriterion_bayesLinearPostCov`,
  `ProbabilityTheory.contDiff_bayesDOptCriterion_bayesLinearPostCov`,
  `ProbabilityTheory.contDiff_bayesExpectedInfoGain_bayesLinearPostCov`,
  `ProbabilityTheory.bayesLinearPostCov_neg`,
  `ProbabilityTheory.bayesLinearPostCov_stackedObsMatrix_smul`,
  `ProbabilityTheory.bayesLinearPostCov_smul_sq`,
  `ProbabilityTheory.exists_coupled_fin_two_bayesLinear_strict_infoGain`,
  `ProbabilityTheory.exists_fin_two_snr_scaling_zero_counterexample`,
  `ProbabilityTheory.exists_fin_two_not_posSemidef_sub_of_not_posSemidef`,
  `ProbabilityTheory.exists_fin_two_inv_blockDiagNoiseCov_singular_ne`.
-/

@[expose] public section

open MeasureTheory Real TauCeti.Probability
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  RealInnerProductSpace

namespace ProbabilityTheory

section PrivateHelpers
private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_add_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by ext i; simp

private lemma toEuclideanLin_sub_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by ext i; simp

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) : (1 : Matrix n n ℝ).toEuclideanLin x = x := by ext i; simp

private lemma inner_toEuclideanLin_right {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    ⟪y, A.toEuclideanLin x⟫ = ⟪Aᵀ.toEuclideanLin y, x⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma inner_toEuclideanLin_comp {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (B : Matrix m m ℝ) (x : EuclideanSpace ℝ n) :
    ⟪A.toEuclideanLin x, B.toEuclideanLin (A.toEuclideanLin x)⟫ =
      ⟪x, (Aᵀ * B * A).toEuclideanLin x⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
  exact Matrix.inner_toEuclideanLin_toEuclideanLin A B x

private lemma inner_toEuclideanLin_symm {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.IsSymm) (x y : EuclideanSpace ℝ m) :
    ⟪x, B.toEuclideanLin y⟫ = ⟪y, B.toEuclideanLin x⟫ := by
  rw [inner_toEuclideanLin_right, hB.eq, real_inner_comm]

private lemma inner_sub_symm_toEuclideanLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) {B : Matrix m m ℝ} (hB : B.IsSymm)
    (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    ⟪x - A.toEuclideanLin y, B.toEuclideanLin (x - A.toEuclideanLin y)⟫ =
      ⟪x, B.toEuclideanLin x⟫ - 2 * ⟪y, (Aᵀ * B).toEuclideanLin x⟫ +
        ⟪y, (Aᵀ * B * A).toEuclideanLin y⟫ := by
  have hc2 : ⟪A.toEuclideanLin y, B.toEuclideanLin x⟫ = ⟪y, (Aᵀ * B).toEuclideanLin x⟫ := by
    rw [real_inner_comm, inner_toEuclideanLin_right A, real_inner_comm, ← toEuclideanLin_mul_apply]
  have hc1 : ⟪x, B.toEuclideanLin (A.toEuclideanLin y)⟫ = ⟪y, (Aᵀ * B).toEuclideanLin x⟫ := by
    rw [inner_toEuclideanLin_symm hB, hc2]
  rw [map_sub B.toEuclideanLin, inner_sub_left, inner_sub_right, inner_sub_right, hc1, hc2,
    inner_toEuclideanLin_comp A B y]; ring

private lemma map_prod_affine_add_multivariateGaussian {nw nx ny : Type*} [Fintype nw]
    [DecidableEq nw] [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]
    (m₀ : EuclideanSpace ℝ nx) {Γ₀ : Matrix nx nx ℝ} {Γₙ : Matrix ny ny ℝ}
    (hΓ₀ : Γ₀.PosSemidef) (hΓₙ : Γₙ.PosSemidef) (M₁ : Matrix nw nx ℝ) (M₂ : Matrix nw ny ℝ)
    (c : EuclideanSpace ℝ nw) :
    ((multivariateGaussian m₀ Γ₀).prod (multivariateGaussian (0 : EuclideanSpace ℝ ny) Γₙ)).map
        (fun p ↦ (M₁.toEuclideanLin p.1 + c) + (M₂.toEuclideanLin p.2 + 0)) =
      multivariateGaussian (M₁.toEuclideanLin m₀ + c) (M₁ * Γ₀ * M₁ᵀ + M₂ * Γₙ * M₂ᵀ) := by
  let f₁ : EuclideanSpace ℝ nx → EuclideanSpace ℝ nw := fun x ↦ M₁.toEuclideanLin x + c
  let f₂ : EuclideanSpace ℝ ny → EuclideanSpace ℝ nw := fun ε ↦ M₂.toEuclideanLin ε + 0
  have hconv : ((multivariateGaussian m₀ Γ₀).prod (multivariateGaussian 0 Γₙ)).map
      (fun p ↦ f₁ p.1 + f₂ p.2) =
      ((multivariateGaussian m₀ Γ₀).map f₁) ∗ ((multivariateGaussian 0 Γₙ).map f₂) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hm₁ : (multivariateGaussian m₀ Γ₀).map f₁ =
      multivariateGaussian (M₁.toEuclideanLin m₀ + c) (M₁ * Γ₀ * M₁ᵀ) :=
    map_affine_multivariateGaussian m₀ hΓ₀ M₁ c
  have hm₂ : (multivariateGaussian 0 Γₙ).map f₂ = multivariateGaussian 0 (M₂ * Γₙ * M₂ᵀ) := by
    simpa [f₂] using map_affine_multivariateGaussian 0 hΓₙ M₂ 0
  have hp₁ : (M₁ * Γ₀ * M₁ᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hΓ₀.mul_mul_conjTranspose_same M₁
  have hp₂ : (M₂ * Γₙ * M₂ᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hΓₙ.mul_mul_conjTranspose_same M₂
  change ((multivariateGaussian m₀ Γ₀).prod (multivariateGaussian 0 Γₙ)).map
    (fun p ↦ f₁ p.1 + f₂ p.2) = _
  rw [hconv, hm₁, hm₂, multivariateGaussian_conv_multivariateGaussian _ 0 hp₁ hp₂, add_zero]
end PrivateHelpers

/-! ### 1. Linear-Gaussian Posterior Covariance, Mean, and Woodbury Precision API -/

section PosteriorCovarianceAndMean
section NoDecidableEqNx
variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq ny]

/-- Posterior covariance matrix
$\Gamma_0 - \Gamma_0 K^\top (K \Gamma_0 K^\top + \Gamma_{\mathrm{n}})^{-1} K \Gamma_0$. -/
noncomputable def bayesLinearPostCov (Γ₀ : Matrix nx nx ℝ) (K : Matrix ny nx ℝ)
    (Γₙ : Matrix ny ny ℝ) : Matrix nx nx ℝ := Γ₀ - Γ₀ * Kᵀ * (K * Γ₀ * Kᵀ + Γₙ)⁻¹ * K * Γ₀

/-- Definitional unfolding of `bayesLinearPostCov Γ₀ K Γₙ`. -/
lemma bayesLinearPostCov_def (Γ₀ : Matrix nx nx ℝ) (K : Matrix ny nx ℝ) (Γₙ : Matrix ny ny ℝ) :
    bayesLinearPostCov Γ₀ K Γₙ = Γ₀ - Γ₀ * Kᵀ * (K * Γ₀ * Kᵀ + Γₙ)⁻¹ * K * Γ₀ := rfl

/-- Entry `(i, j)` of `bayesLinearPostCov Γ₀ K Γₙ`. -/
@[simp, grind =] lemma bayesLinearPostCov_apply (Γ₀ : Matrix nx nx ℝ) (K : Matrix ny nx ℝ)
    (Γₙ : Matrix ny ny ℝ) (i j : nx) :
    bayesLinearPostCov Γ₀ K Γₙ i j = (Γ₀ - Γ₀ * Kᵀ * (K * Γ₀ * Kᵀ + Γₙ)⁻¹ * K * Γ₀) i j := rfl

/-- At zero observation operator `K = 0`, `bayesLinearPostCov Γ₀ 0 Γₙ = Γ₀`. -/
@[simp] lemma bayesLinearPostCov_zero_obs (Γ₀ : Matrix nx nx ℝ) (Γₙ : Matrix ny ny ℝ) :
    bayesLinearPostCov Γ₀ (0 : Matrix ny nx ℝ) Γₙ = Γ₀ := by simp [bayesLinearPostCov_def]

/-- If `Γ₀` and `Γₙ` are symmetric, then `bayesLinearPostCov Γ₀ K Γₙ` is symmetric. -/
theorem isSymm_bayesLinearPostCov {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ)
    {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.IsSymm) (hΓₙ : Γₙ.IsSymm) :
    (bayesLinearPostCov Γ₀ K Γₙ).IsSymm := by
  set S := K * Γ₀ * Kᵀ + Γₙ
  have hS : S.IsSymm := by
    dsimp only [S]; rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hΓ₀.eq, hΓₙ.eq, Matrix.mul_assoc]
  have hSinv : S⁻¹ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS.eq]
  rw [bayesLinearPostCov_def, Matrix.IsSymm, Matrix.transpose_sub, hΓ₀.eq]
  change Γ₀ - (Γ₀ * Kᵀ * S⁻¹ * K * Γ₀)ᵀ = Γ₀ - Γ₀ * Kᵀ * S⁻¹ * K * Γ₀
  congr 1; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hΓ₀.eq, hSinv,
    Matrix.mul_assoc]

/-- Posterior mean vector
$m_0 + \Gamma_0 K^\top (K \Gamma_0 K^\top + \Gamma_{\mathrm{n}})^{-1} (y - K m_0)$. -/
noncomputable def bayesLinearPostMean (m₀ : nx → ℝ) (Γ₀ : Matrix nx nx ℝ) (K : Matrix ny nx ℝ)
    (Γₙ : Matrix ny ny ℝ) (y : ny → ℝ) : nx → ℝ :=
  m₀ + (Γ₀ * Kᵀ * (K * Γ₀ * Kᵀ + Γₙ)⁻¹) *ᵥ (y - K *ᵥ m₀)

/-- Definitional unfolding of `bayesLinearPostMean m₀ Γ₀ K Γₙ y`. -/
lemma bayesLinearPostMean_def (m₀ : nx → ℝ) (Γ₀ : Matrix nx nx ℝ) (K : Matrix ny nx ℝ)
    (Γₙ : Matrix ny ny ℝ) (y : ny → ℝ) : bayesLinearPostMean m₀ Γ₀ K Γₙ y =
      m₀ + (Γ₀ * Kᵀ * (K * Γ₀ * Kᵀ + Γₙ)⁻¹) *ᵥ (y - K *ᵥ m₀) := rfl

/-- Coordinate `i` of `bayesLinearPostMean m₀ Γ₀ K Γₙ y`. -/
@[simp, grind =] lemma bayesLinearPostMean_apply (m₀ : nx → ℝ) (Γ₀ : Matrix nx nx ℝ)
    (K : Matrix ny nx ℝ) (Γₙ : Matrix ny ny ℝ) (y : ny → ℝ) (i : nx) :
    bayesLinearPostMean m₀ Γ₀ K Γₙ y i =
      m₀ i + ((Γ₀ * Kᵀ * (K * Γ₀ * Kᵀ + Γₙ)⁻¹) *ᵥ (y - K *ᵥ m₀)) i := rfl

/-- At `y = K *ᵥ m₀`, `bayesLinearPostMean m₀ Γ₀ K Γₙ (K *ᵥ m₀) = m₀`. -/
@[simp] lemma bayesLinearPostMean_self (m₀ : nx → ℝ) (Γ₀ : Matrix nx nx ℝ) (K : Matrix ny nx ℝ)
    (Γₙ : Matrix ny ny ℝ) : bayesLinearPostMean m₀ Γ₀ K Γₙ (K *ᵥ m₀) = m₀ := by
  simp [bayesLinearPostMean_def]

/-- Euclidean-space posterior mean wrapper on `EuclideanSpace ℝ nx` and `EuclideanSpace ℝ ny`. -/
noncomputable def bayesLinearPostMeanEuclid (m₀ : EuclideanSpace ℝ nx) (Γ₀ : Matrix nx nx ℝ)
    (K : Matrix ny nx ℝ) (Γₙ : Matrix ny ny ℝ) (y : EuclideanSpace ℝ ny) : EuclideanSpace ℝ nx :=
  WithLp.toLp 2 (bayesLinearPostMean m₀.ofLp Γ₀ K Γₙ y.ofLp)

/-- Definitional unfolding of `bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y`. -/
lemma bayesLinearPostMeanEuclid_def (m₀ : EuclideanSpace ℝ nx) (Γ₀ : Matrix nx nx ℝ)
    (K : Matrix ny nx ℝ) (Γₙ : Matrix ny ny ℝ) (y : EuclideanSpace ℝ ny) :
    bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y =
      WithLp.toLp 2 (bayesLinearPostMean m₀.ofLp Γ₀ K Γₙ y.ofLp) := rfl

/-- Coordinate `i` of `bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y`. -/
@[simp, grind =] lemma bayesLinearPostMeanEuclid_apply (m₀ : EuclideanSpace ℝ nx)
    (Γ₀ : Matrix nx nx ℝ) (K : Matrix ny nx ℝ) (Γₙ : Matrix ny ny ℝ)
    (y : EuclideanSpace ℝ ny) (i : nx) :
    (bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y) i =
      bayesLinearPostMean m₀.ofLp Γ₀ K Γₙ y.ofLp i := rfl

/-- If `Γ₀.PosSemidef` and `Γₙ.PosDef`, then `bayesLinearPostCov Γ₀ K Γₙ` is positive
semidefinite. -/
theorem posSemidef_bayesLinearPostCov {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ)
    {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosSemidef) (hΓₙ : Γₙ.PosDef) :
    (bayesLinearPostCov Γ₀ K Γₙ).PosSemidef := by
  classical
  have h : bayesLinearPostCov Γ₀ K Γₙ = kalmanMeasUpdateCov K Γₙ Γ₀ := by
    rw [bayesLinearPostCov_def, kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def]
  rw [h]; exact posSemidef_kalmanMeasUpdateCov K hΓ₀ hΓₙ

/-- If `Γ₀.PosDef` and `Γₙ.PosDef`, then `bayesLinearPostCov Γ₀ K Γₙ` is positive definite. -/
theorem posDef_bayesLinearPostCov {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ)
    {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) :
    (bayesLinearPostCov Γ₀ K Γₙ).PosDef := by
  classical
  have h : bayesLinearPostCov Γ₀ K Γₙ = kalmanMeasUpdateCov K Γₙ Γ₀ := by
    rw [bayesLinearPostCov_def, kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def]
  rw [h]; exact posDef_kalmanMeasUpdateCov_of_posDef K hΓ₀ hΓₙ

/-- Loewner variance reduction `(Γ₀ - bayesLinearPostCov Γ₀ K Γₙ).PosSemidef` for `Γ₀.PosSemidef`
and `Γₙ.PosDef`. -/
theorem posSemidef_sub_bayesLinearPostCov {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ)
    {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosSemidef) (hΓₙ : Γₙ.PosDef) :
    (Γ₀ - bayesLinearPostCov Γ₀ K Γₙ).PosSemidef := by
  have hS : (K * Γ₀ * Kᵀ + Γₙ).PosDef := posDef_kalmanInnovCov K hΓ₀ hΓₙ
  have hdiff : Γ₀ - bayesLinearPostCov Γ₀ K Γₙ =
      (K * Γ₀)ᴴ * (K * Γ₀ * Kᵀ + Γₙ)⁻¹ * (K * Γ₀) := by
    rw [bayesLinearPostCov_def, sub_sub_cancel, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, hΓ₀.isHermitian.isSymm.eq]; simp only [Matrix.mul_assoc]
  rw [hdiff]; exact hS.inv.posSemidef.conjTranspose_mul_mul_same (K * Γ₀)

/-- Loewner order bound `bayesLinearPostCov Γ₀ K Γₙ ≤ Γ₀` when `Γ₀.PosSemidef` and `Γₙ.PosDef`. -/
theorem bayesLinearPostCov_le_self {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ)
    {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosSemidef) (hΓₙ : Γₙ.PosDef) :
    bayesLinearPostCov Γ₀ K Γₙ ≤ Γ₀ :=
  Matrix.le_iff.mpr (posSemidef_sub_bayesLinearPostCov K hΓ₀ hΓₙ)

private lemma gain_eq_postCov_mul_inv {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ)
    {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosSemidef) (hΓₙ : Γₙ.PosDef) :
    Γ₀ * Kᵀ * (K * Γ₀ * Kᵀ + Γₙ)⁻¹ = bayesLinearPostCov Γ₀ K Γₙ * Kᵀ * Γₙ⁻¹ := by
  classical
  rw [← kalmanFilterGain_def, kalmanFilterGain_eq_mul_inv K hΓ₀ hΓₙ,
    bayesLinearPostCov_def, kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def]
end NoDecidableEqNx

section WoodburyAndDeterminant
variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- Unconditional coincidence `bayesLinearPostCov Γ₀ K Γₙ = kalmanMeasUpdateCov K Γₙ Γ₀`. -/
theorem bayesLinearPostCov_eq_kalmanMeasUpdateCov (Γ₀ : Matrix nx nx ℝ) (K : Matrix ny nx ℝ)
    (Γₙ : Matrix ny ny ℝ) : bayesLinearPostCov Γ₀ K Γₙ = kalmanMeasUpdateCov K Γₙ Γ₀ := by
  rw [bayesLinearPostCov_def, kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def]

/-- Euclidean linear-operator representation of `bayesLinearPostMeanEuclid`. -/
theorem bayesLinearPostMeanEuclid_eq_add_toEuclideanLin (m₀ : EuclideanSpace ℝ nx)
    (Γ₀ : Matrix nx nx ℝ) (K : Matrix ny nx ℝ) (Γₙ : Matrix ny ny ℝ)
    (y : EuclideanSpace ℝ ny) : bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y =
      m₀ + (Γ₀ * Kᵀ * (K * Γ₀ * Kᵀ + Γₙ)⁻¹).toEuclideanLin (y - K.toEuclideanLin m₀) := by
  ext i; simp only [bayesLinearPostMeanEuclid_apply, bayesLinearPostMean_apply, PiLp.add_apply,
    Matrix.toLpLin_apply]; rfl

/-- When `Γ₀.PosDef` and `Γₙ.PosDef`, `0 < (bayesLinearPostCov Γ₀ K Γₙ).det`. -/
theorem det_bayesLinearPostCov_pos {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ)
    {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) :
    0 < (bayesLinearPostCov Γ₀ K Γₙ).det := (posDef_bayesLinearPostCov K hΓ₀ hΓₙ).det_pos

/-- Determinant monotonicity `(bayesLinearPostCov Γ₀ K Γₙ).det ≤ Γ₀.det` for `Γ₀.PosSemidef` and
`Γₙ.PosDef`. -/
theorem det_bayesLinearPostCov_le {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ)
    {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosSemidef) (hΓₙ : Γₙ.PosDef) :
    (bayesLinearPostCov Γ₀ K Γₙ).det ≤ Γ₀.det :=
  (posSemidef_bayesLinearPostCov K hΓ₀ hΓₙ).det_le_det (bayesLinearPostCov_le_self K hΓ₀ hΓₙ)

/-- Sherman–Morrison–Woodbury precision identity
`bayesLinearPostCov Γ₀ K Γₙ = (Γ₀⁻¹ + Kᵀ * Γₙ⁻¹ * K)⁻¹` for `Γ₀.PosDef` and `Γₙ.PosDef`. -/
theorem bayesLinearPostCov_eq_inv_precision {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ)
    {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) :
    bayesLinearPostCov Γ₀ K Γₙ = (Γ₀⁻¹ + Kᵀ * Γₙ⁻¹ * K)⁻¹ := by
  rw [bayesLinearPostCov_eq_kalmanMeasUpdateCov, kalmanMeasUpdateCov_eq_inv_precision K hΓ₀ hΓₙ]

/-- Additive precision update `(bayesLinearPostCov Γ₀ K Γₙ)⁻¹ = Γ₀⁻¹ + Kᵀ * Γₙ⁻¹ * K` for
`Γ₀.PosDef` and `Γₙ.PosDef`. -/
theorem inv_bayesLinearPostCov_eq_precision {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ)
    {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) :
    (bayesLinearPostCov Γ₀ K Γₙ)⁻¹ = Γ₀⁻¹ + Kᵀ * Γₙ⁻¹ * K := by
  rw [bayesLinearPostCov_eq_kalmanMeasUpdateCov, inv_kalmanMeasUpdateCov_eq_precision K hΓ₀ hΓₙ]

/-- Precision normal-equation representation of the posterior mean for `Γ₀.PosDef` and
`Γₙ.PosDef`. -/
theorem bayesLinearPostMean_eq_mulVec_precision (m₀ : nx → ℝ) {Γ₀ : Matrix nx nx ℝ}
    (K : Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) (y : ny → ℝ) :
    bayesLinearPostMean m₀ Γ₀ K Γₙ y =
      bayesLinearPostCov Γ₀ K Γₙ *ᵥ (Γ₀⁻¹ *ᵥ m₀ + Kᵀ *ᵥ (Γₙ⁻¹ *ᵥ y)) := by
  set L := Γ₀ * Kᵀ * (K * Γ₀ * Kᵀ + Γₙ)⁻¹
  have hΓ₀_inv := Matrix.mul_nonsing_inv Γ₀ (Matrix.isUnit_iff_isUnit_det _ |>.mp hΓ₀.isUnit)
  have hPost_inv : bayesLinearPostCov Γ₀ K Γₙ * Γ₀⁻¹ = 1 - L * K := by
    rw [bayesLinearPostCov_eq_kalmanMeasUpdateCov, kalmanMeasUpdateCov_def, kalmanFilterGain_def]
    change (1 - L * K) * Γ₀ * Γ₀⁻¹ = 1 - L * K; rw [Matrix.mul_assoc, hΓ₀_inv, Matrix.mul_one]
  have hL : bayesLinearPostCov Γ₀ K Γₙ * Kᵀ * Γₙ⁻¹ = L :=
    (gain_eq_postCov_mul_inv K hΓ₀.posSemidef hΓₙ).symm
  have hLy : bayesLinearPostCov Γ₀ K Γₙ *ᵥ (Kᵀ *ᵥ (Γₙ⁻¹ *ᵥ y)) = L *ᵥ y := by
    rw [Matrix.mulVec_mulVec y Kᵀ Γₙ⁻¹,
      Matrix.mulVec_mulVec y (bayesLinearPostCov Γ₀ K Γₙ) (Kᵀ * Γₙ⁻¹), ← Matrix.mul_assoc, hL]
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec m₀ (bayesLinearPostCov Γ₀ K Γₙ) Γ₀⁻¹, hPost_inv,
    Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec m₀ L K, hLy,
    bayesLinearPostMean_def]
  change m₀ + L *ᵥ (y - K *ᵥ m₀) = m₀ - L *ᵥ (K *ᵥ m₀) + L *ᵥ y; rw [Matrix.mulVec_sub]; abel

/-- Euclidean precision normal-equation form of `bayesLinearPostMeanEuclid`. -/
theorem bayesLinearPostMeanEuclid_eq_toEuclideanLin_precision (m₀ : EuclideanSpace ℝ nx)
    {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef)
    (hΓₙ : Γₙ.PosDef) (y : EuclideanSpace ℝ ny) : bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y =
      (bayesLinearPostCov Γ₀ K Γₙ).toEuclideanLin
        (Γ₀⁻¹.toEuclideanLin m₀ + Kᵀ.toEuclideanLin (Γₙ⁻¹.toEuclideanLin y)) := by
  ext i; have h := congr_fun (bayesLinearPostMean_eq_mulVec_precision m₀.ofLp K hΓ₀ hΓₙ y.ofLp) i
  simp only [bayesLinearPostMeanEuclid_apply, Matrix.toLpLin_apply]; exact h
end WoodburyAndDeterminant
end PosteriorCovarianceAndMean

/-! ### 2. Multi-Stage Stacked Assimilation Versus Sequential Recursion -/

section MultiStageEquivalence
section StackedDefinitions
variable {nx ny : Type*}

/-- Multi-stage stacked observation matrix `stackedObsMatrix K : Matrix (Fin k × ny) nx ℝ`. -/
def stackedObsMatrix {k : ℕ} (K : Fin k → Matrix ny nx ℝ) : Matrix (Fin k × ny) nx ℝ :=
  Matrix.of fun p l ↦ K p.1 p.2 l

/-- Definitional unfolding of `stackedObsMatrix K`. -/
lemma stackedObsMatrix_def {k : ℕ} (K : Fin k → Matrix ny nx ℝ) :
    stackedObsMatrix K = Matrix.of fun p l ↦ K p.1 p.2 l := rfl

/-- Entry `(p, l)` of `stackedObsMatrix K`. -/
@[simp, grind =] lemma stackedObsMatrix_apply {k : ℕ} (K : Fin k → Matrix ny nx ℝ)
    (p : Fin k × ny) (l : nx) : stackedObsMatrix K p l = K p.1 p.2 l := rfl

/-- Multi-stage block-diagonal observation noise covariance matrix on `Fin k × ny`. -/
def blockDiagNoiseCov {k : ℕ} (Γₙ : Fin k → Matrix ny ny ℝ) :
    Matrix (Fin k × ny) (Fin k × ny) ℝ :=
  Matrix.of fun p₁ p₂ ↦ if p₁.1 = p₂.1 then Γₙ p₁.1 p₁.2 p₂.2 else 0

/-- Definitional unfolding of `blockDiagNoiseCov Γₙ`. -/
lemma blockDiagNoiseCov_def {k : ℕ} (Γₙ : Fin k → Matrix ny ny ℝ) :
    blockDiagNoiseCov Γₙ = Matrix.of fun p₁ p₂ ↦ if p₁.1 = p₂.1 then Γₙ p₁.1 p₁.2 p₂.2 else 0 :=
  rfl

/-- Entry `(p₁, p₂)` of `blockDiagNoiseCov Γₙ`. -/
@[simp, grind =] lemma blockDiagNoiseCov_apply {k : ℕ} (Γₙ : Fin k → Matrix ny ny ℝ)
    (p₁ p₂ : Fin k × ny) :
    blockDiagNoiseCov Γₙ p₁ p₂ = if p₁.1 = p₂.1 then Γₙ p₁.1 p₁.2 p₂.2 else 0 := rfl

/-- Multi-stage stacked observation vector `stackedObsVec y : Fin k × ny → ℝ`. -/
def stackedObsVec {k : ℕ} (y : Fin k → ny → ℝ) : Fin k × ny → ℝ := fun p ↦ y p.1 p.2

/-- Definitional unfolding of `stackedObsVec y`. -/
lemma stackedObsVec_def {k : ℕ} (y : Fin k → ny → ℝ) : stackedObsVec y = fun p ↦ y p.1 p.2 := rfl

/-- Entry `p` of `stackedObsVec y`. -/
@[simp, grind =] lemma stackedObsVec_apply {k : ℕ} (y : Fin k → ny → ℝ) (p : Fin k × ny) :
    stackedObsVec y p = y p.1 p.2 := rfl

private lemma blockDiagNoiseCov_one [DecidableEq ny] (k : ℕ) :
    blockDiagNoiseCov (fun _ : Fin k ↦ (1 : Matrix ny ny ℝ)) = 1 := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; simp only [blockDiagNoiseCov_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hj : j₁ = j₂ <;> simp [hj]
end StackedDefinitions

section BlockDiagAlgebra
variable {nx ny : Type*} [Fintype ny]
private lemma blockDiagNoiseCov_mulVec {k : ℕ} (M : Fin k → Matrix ny ny ℝ)
    (v : Fin k × ny → ℝ) (p : Fin k × ny) :
    (blockDiagNoiseCov M *ᵥ v) p = (M p.1 *ᵥ fun i ↦ v (p.1, i)) p.2 := by
  simp only [Matrix.mulVec, dotProduct, blockDiagNoiseCov_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · simp
  · intro j' _ hj'; exact Finset.sum_eq_zero fun i₂ _ ↦ by simp [Ne.symm hj']
  · intro hj; exact absurd (Finset.mem_univ p.1) hj

private lemma blockDiagNoiseCov_mul {k : ℕ} (A B : Fin k → Matrix ny ny ℝ) :
    blockDiagNoiseCov A * blockDiagNoiseCov B = blockDiagNoiseCov (fun j ↦ A j * B j) := by
  ext p₁ p₂; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : p₁.1 = p₂.1
  · simp only [blockDiagNoiseCov_apply, h, ↓reduceIte]; rw [Finset.sum_eq_single p₂.1]
    · simp [Matrix.mul_apply]
    · intro j _ hj; exact Finset.sum_eq_zero fun m _ ↦ by simp [hj]
    · intro hp; exact absurd (Finset.mem_univ p₂.1) hp
  · simp only [blockDiagNoiseCov_apply, h, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hj : p₁.1 = j
    · subst hj; simp [h]
    · simp [hj]

private lemma blockDiagNoiseCov_mul_stackedObsMatrix {k : ℕ} (M : Fin k → Matrix ny ny ℝ)
    (K : Fin k → Matrix ny nx ℝ) :
    blockDiagNoiseCov M * stackedObsMatrix K = stackedObsMatrix (fun j ↦ M j * K j) := by
  ext ⟨j, i⟩ l; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp [Matrix.mul_apply]
  · intro j' _ hj'; exact Finset.sum_eq_zero fun m _ ↦ by simp [Ne.symm hj']
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma transpose_stackedObsMatrix_mul_stackedObsMatrix {k : ℕ}
    (A B : Fin k → Matrix ny nx ℝ) :
    (stackedObsMatrix A)ᵀ * stackedObsMatrix B = ∑ j : Fin k, (A j)ᵀ * B j := by
  ext l₁ l₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, stackedObsMatrix_apply,
    Matrix.sum_apply]; exact Fintype.sum_prod_type _
end BlockDiagAlgebra

/-- When every stage noise covariance `Γₙ j` is positive definite, `blockDiagNoiseCov Γₙ` is
positive definite. -/
theorem posDef_blockDiagNoiseCov {ny : Type*} [Finite ny] {k : ℕ} {Γₙ : Fin k → Matrix ny ny ℝ}
    (hΓₙ : ∀ j : Fin k, (Γₙ j).PosDef) : (blockDiagNoiseCov Γₙ).PosDef := by
  let _ : Fintype ny := Fintype.ofFinite ny
  have hsymm : (blockDiagNoiseCov Γₙ).IsHermitian := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    by_cases hj : j₂ = j₁
    · subst hj; simpa [Matrix.conjTranspose_apply] using (hΓₙ j₂).isHermitian.apply i₁ i₂
    · simp [hj, Ne.symm hj]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hquad : star v ⬝ᵥ (blockDiagNoiseCov Γₙ *ᵥ v) =
      ∑ j : Fin k, star (fun i ↦ v (j, i)) ⬝ᵥ (Γₙ j *ᵥ fun i ↦ v (j, i)) := by
    simp only [star_trivial, dotProduct]; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [blockDiagNoiseCov_mulVec]
  obtain ⟨⟨j₀, i₀⟩, hv₀⟩ : ∃ p, v p ≠ 0 := Function.ne_iff.mp hv
  rw [hquad]; exact Finset.sum_pos'
    (fun j _ ↦ (hΓₙ j).posSemidef.dotProduct_mulVec_nonneg (fun i ↦ v (j, i)))
    ⟨j₀, Finset.mem_univ j₀, (hΓₙ j₀).dotProduct_mulVec_pos fun h0 ↦ hv₀ (congr_fun h0 i₀)⟩

section BlockDiagInv
variable {nx ny : Type*} [Fintype ny] [DecidableEq ny]

/-- Blockwise inverse formula `(blockDiagNoiseCov Γₙ)⁻¹ = blockDiagNoiseCov (fun j ↦ (Γₙ j)⁻¹)`
when `∀ j, (Γₙ j).PosDef`. -/
theorem inv_blockDiagNoiseCov {k : ℕ} {Γₙ : Fin k → Matrix ny ny ℝ}
    (hΓₙ : ∀ j : Fin k, (Γₙ j).PosDef) :
    (blockDiagNoiseCov Γₙ)⁻¹ = blockDiagNoiseCov (fun j ↦ (Γₙ j)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [blockDiagNoiseCov_mul]
  have h1 : (fun j : Fin k ↦ Γₙ j * (Γₙ j)⁻¹) = fun _ ↦ (1 : Matrix ny ny ℝ) := funext fun j ↦
    Matrix.mul_nonsing_inv (Γₙ j) (Matrix.isUnit_iff_isUnit_det _ |>.mp (hΓₙ j).isUnit)
  rw [h1, blockDiagNoiseCov_one]

/-- Additive precision decomposition `(stackedObsMatrix K)ᵀ * (blockDiagNoiseCov Γₙ)⁻¹ *
stackedObsMatrix K = ∑ j, (K j)ᵀ * (Γₙ j)⁻¹ * K j` when `∀ j, (Γₙ j).PosDef`. -/
theorem transpose_stackedObsMatrix_mul_inv_blockDiagNoiseCov_mul {k : ℕ}
    (K : Fin k → Matrix ny nx ℝ) {Γₙ : Fin k → Matrix ny ny ℝ} (hΓₙ : ∀ j : Fin k, (Γₙ j).PosDef) :
    (stackedObsMatrix K)ᵀ * (blockDiagNoiseCov Γₙ)⁻¹ * stackedObsMatrix K =
      ∑ j : Fin k, (K j)ᵀ * (Γₙ j)⁻¹ * K j := by
  rw [inv_blockDiagNoiseCov hΓₙ, Matrix.mul_assoc, blockDiagNoiseCov_mul_stackedObsMatrix,
    transpose_stackedObsMatrix_mul_stackedObsMatrix]
  exact Finset.sum_congr rfl fun j _ ↦ (Matrix.mul_assoc _ _ _).symm

/-- Additive normal-vector decomposition `(stackedObsMatrix K)ᵀ *ᵥ ((blockDiagNoiseCov Γₙ)⁻¹ *ᵥ
stackedObsVec y) = ∑ j, (K j)ᵀ *ᵥ ((Γₙ j)⁻¹ *ᵥ y j)` when `∀ j, (Γₙ j).PosDef`. -/
theorem transpose_stackedObsMatrix_mulVec_inv_blockDiagNoiseCov {k : ℕ}
    (K : Fin k → Matrix ny nx ℝ) {Γₙ : Fin k → Matrix ny ny ℝ}
    (hΓₙ : ∀ j : Fin k, (Γₙ j).PosDef) (y : Fin k → ny → ℝ) :
    (stackedObsMatrix K)ᵀ *ᵥ ((blockDiagNoiseCov Γₙ)⁻¹ *ᵥ stackedObsVec y) =
      ∑ j : Fin k, (K j)ᵀ *ᵥ ((Γₙ j)⁻¹ *ᵥ y j) := by
  rw [inv_blockDiagNoiseCov hΓₙ,
    funext (blockDiagNoiseCov_mulVec (fun j ↦ (Γₙ j)⁻¹) (stackedObsVec y))]
  ext l; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, stackedObsMatrix_apply,
    stackedObsVec_apply, Finset.sum_apply]; exact Fintype.sum_prod_type _
end BlockDiagInv

section SequentialRecursion
variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq ny]

/-- Sequential $k$-stage Bayesian linear-Gaussian posterior covariance recursion. -/
noncomputable def seqBayesLinearPostCov (Γ₀ : Matrix nx nx ℝ) :
    ∀ {k : ℕ}, (Fin k → Matrix ny nx ℝ) → (Fin k → Matrix ny ny ℝ) → Matrix nx nx ℝ
  | 0, _, _ => Γ₀
  | k + 1, K, Γₙ => bayesLinearPostCov
      (seqBayesLinearPostCov Γ₀ (fun j : Fin k ↦ K j.castSucc) (fun j : Fin k ↦ Γₙ j.castSucc))
      (K (Fin.last k)) (Γₙ (Fin.last k))

/-- At stage `0`, `seqBayesLinearPostCov Γ₀ K Γₙ = Γ₀`. -/
@[simp, grind =] lemma seqBayesLinearPostCov_zero (Γ₀ : Matrix nx nx ℝ)
    (K : Fin 0 → Matrix ny nx ℝ) (Γₙ : Fin 0 → Matrix ny ny ℝ) :
    seqBayesLinearPostCov Γ₀ K Γₙ = Γ₀ := rfl

/-- One-step recursion for `seqBayesLinearPostCov` at `k + 1`. -/
@[simp, grind =] lemma seqBayesLinearPostCov_succ (Γ₀ : Matrix nx nx ℝ) {k : ℕ}
    (K : Fin (k + 1) → Matrix ny nx ℝ) (Γₙ : Fin (k + 1) → Matrix ny ny ℝ) :
    seqBayesLinearPostCov Γ₀ K Γₙ = bayesLinearPostCov
      (seqBayesLinearPostCov Γ₀ (fun j : Fin k ↦ K j.castSucc) (fun j : Fin k ↦ Γₙ j.castSucc))
      (K (Fin.last k)) (Γₙ (Fin.last k)) := rfl

/-- Sequential $k$-stage Bayesian linear-Gaussian posterior mean recursion. -/
noncomputable def seqBayesLinearPostMean (m₀ : nx → ℝ) (Γ₀ : Matrix nx nx ℝ) :
    ∀ {k : ℕ}, (Fin k → Matrix ny nx ℝ) → (Fin k → Matrix ny ny ℝ) → (Fin k → ny → ℝ) → nx → ℝ
  | 0, _, _, _ => m₀
  | k + 1, K, Γₙ, y => bayesLinearPostMean
      (seqBayesLinearPostMean m₀ Γ₀ (fun j : Fin k ↦ K j.castSucc)
        (fun j : Fin k ↦ Γₙ j.castSucc) (fun j : Fin k ↦ y j.castSucc))
      (seqBayesLinearPostCov Γ₀ (fun j : Fin k ↦ K j.castSucc) (fun j : Fin k ↦ Γₙ j.castSucc))
      (K (Fin.last k)) (Γₙ (Fin.last k)) (y (Fin.last k))

/-- At stage `0`, `seqBayesLinearPostMean m₀ Γ₀ K Γₙ y = m₀`. -/
@[simp, grind =] lemma seqBayesLinearPostMean_zero (m₀ : nx → ℝ) (Γ₀ : Matrix nx nx ℝ)
    (K : Fin 0 → Matrix ny nx ℝ) (Γₙ : Fin 0 → Matrix ny ny ℝ) (y : Fin 0 → ny → ℝ) :
    seqBayesLinearPostMean m₀ Γ₀ K Γₙ y = m₀ := rfl

/-- One-step recursion for `seqBayesLinearPostMean` at `k + 1`. -/
@[simp, grind =] lemma seqBayesLinearPostMean_succ (m₀ : nx → ℝ) (Γ₀ : Matrix nx nx ℝ) {k : ℕ}
    (K : Fin (k + 1) → Matrix ny nx ℝ) (Γₙ : Fin (k + 1) → Matrix ny ny ℝ)
    (y : Fin (k + 1) → ny → ℝ) : seqBayesLinearPostMean m₀ Γ₀ K Γₙ y = bayesLinearPostMean
      (seqBayesLinearPostMean m₀ Γ₀ (fun j : Fin k ↦ K j.castSucc)
        (fun j : Fin k ↦ Γₙ j.castSucc) (fun j : Fin k ↦ y j.castSucc))
      (seqBayesLinearPostCov Γ₀ (fun j : Fin k ↦ K j.castSucc) (fun j : Fin k ↦ Γₙ j.castSucc))
      (K (Fin.last k)) (Γₙ (Fin.last k)) (y (Fin.last k)) := rfl

/-- Positive definiteness of `seqBayesLinearPostCov Γ₀ K Γₙ` for `Γ₀.PosDef` and
`∀ j, (Γₙ j).PosDef`. -/
theorem posDef_seqBayesLinearPostCov {Γ₀ : Matrix nx nx ℝ} {k : ℕ} (K : Fin k → Matrix ny nx ℝ)
    {Γₙ : Fin k → Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : ∀ j : Fin k, (Γₙ j).PosDef) :
    (seqBayesLinearPostCov Γ₀ K Γₙ).PosDef := by
  induction k with
  | zero => exact hΓ₀
  | succ k ih =>
    rw [seqBayesLinearPostCov_succ]; exact posDef_bayesLinearPostCov (K (Fin.last k))
      (ih (fun j ↦ K j.castSucc) (fun j ↦ hΓₙ j.castSucc)) (hΓₙ (Fin.last k))
end SequentialRecursion

section BatchVsSequentialProofs
variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- Precision sum identity `(seqBayesLinearPostCov Γ₀ K Γₙ)⁻¹ = Γ₀⁻¹ + ∑ j, (K j)ᵀ * (Γₙ j)⁻¹ * K j`
for `Γ₀.PosDef` and `∀ j, (Γₙ j).PosDef`. -/
theorem inv_seqBayesLinearPostCov_eq_precision_sum {Γ₀ : Matrix nx nx ℝ} {k : ℕ}
    (K : Fin k → Matrix ny nx ℝ) {Γₙ : Fin k → Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef)
    (hΓₙ : ∀ j : Fin k, (Γₙ j).PosDef) :
    (seqBayesLinearPostCov Γ₀ K Γₙ)⁻¹ = Γ₀⁻¹ + ∑ j : Fin k, (K j)ᵀ * (Γₙ j)⁻¹ * K j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpd := posDef_seqBayesLinearPostCov (fun j : Fin k ↦ K j.castSucc) hΓ₀
      (fun j ↦ hΓₙ j.castSucc)
    rw [seqBayesLinearPostCov_succ,
      inv_bayesLinearPostCov_eq_precision (K (Fin.last k)) hpd (hΓₙ (Fin.last k)),
      ih (fun j ↦ K j.castSucc) (fun j ↦ hΓₙ j.castSucc), add_assoc, Fin.sum_univ_castSucc]

/-- Sequential normal-equation identity for `seqBayesLinearPostMean`. -/
theorem seqBayesLinearPostMean_eq_mulVec_precision_sum (m₀ : nx → ℝ) {Γ₀ : Matrix nx nx ℝ} {k : ℕ}
    (K : Fin k → Matrix ny nx ℝ) {Γₙ : Fin k → Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef)
    (hΓₙ : ∀ j : Fin k, (Γₙ j).PosDef) (y : Fin k → ny → ℝ) :
    seqBayesLinearPostMean m₀ Γ₀ K Γₙ y = seqBayesLinearPostCov Γ₀ K Γₙ *ᵥ
      (Γ₀⁻¹ *ᵥ m₀ + ∑ j : Fin k, (K j)ᵀ *ᵥ ((Γₙ j)⁻¹ *ᵥ y j)) := by
  induction k with
  | zero =>
    have h := Matrix.mul_nonsing_inv Γ₀ (Matrix.isUnit_iff_isUnit_det _ |>.mp hΓ₀.isUnit)
    simp [Matrix.mulVec_mulVec, h]
  | succ k ih =>
    set K' : Fin k → Matrix ny nx ℝ := fun j ↦ K j.castSucc
    set Γₙ' : Fin k → Matrix ny ny ℝ := fun j ↦ Γₙ j.castSucc
    have hpd := posDef_seqBayesLinearPostCov K' hΓ₀ (fun j ↦ hΓₙ j.castSucc)
    have hinv := Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hpd.isUnit)
    rw [seqBayesLinearPostMean_succ, seqBayesLinearPostCov_succ,
      bayesLinearPostMean_eq_mulVec_precision _ (K (Fin.last k)) hpd (hΓₙ (Fin.last k))
        (y (Fin.last k)),
      ih K' (fun j ↦ hΓₙ j.castSucc) (fun j ↦ y j.castSucc), Matrix.mulVec_mulVec, hinv,
      Matrix.one_mulVec, add_assoc, Fin.sum_univ_castSucc]
end BatchVsSequentialProofs

section BatchVsSequentialEquivalence
variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq ny]

/-- **Multi-stage covariance equivalence**: sequential $k$-step Bayesian assimilation equals
single-batch assimilation of `stackedObsMatrix K` and `blockDiagNoiseCov Γₙ`. -/
theorem seqBayesLinearPostCov_eq_stacked {Γ₀ : Matrix nx nx ℝ} {k : ℕ}
    (K : Fin k → Matrix ny nx ℝ) {Γₙ : Fin k → Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef)
    (hΓₙ : ∀ j : Fin k, (Γₙ j).PosDef) : seqBayesLinearPostCov Γ₀ K Γₙ =
      bayesLinearPostCov Γ₀ (stackedObsMatrix K) (blockDiagNoiseCov Γₙ) := by
  classical
  have hseq := posDef_seqBayesLinearPostCov K hΓ₀ hΓₙ
  rw [bayesLinearPostCov_eq_inv_precision (stackedObsMatrix K) hΓ₀ (posDef_blockDiagNoiseCov hΓₙ),
    transpose_stackedObsMatrix_mul_inv_blockDiagNoiseCov_mul K hΓₙ,
    ← inv_seqBayesLinearPostCov_eq_precision_sum K hΓ₀ hΓₙ,
    Matrix.nonsing_inv_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hseq.isUnit)]

/-- **Multi-stage posterior mean equivalence**: sequential $k$-step Bayesian assimilation equals
single-batch assimilation of `stackedObsMatrix K`, `blockDiagNoiseCov Γₙ`, and `stackedObsVec y`. -/
theorem seqBayesLinearPostMean_eq_stacked (m₀ : nx → ℝ) {Γ₀ : Matrix nx nx ℝ} {k : ℕ}
    (K : Fin k → Matrix ny nx ℝ) {Γₙ : Fin k → Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef)
    (hΓₙ : ∀ j : Fin k, (Γₙ j).PosDef) (y : Fin k → ny → ℝ) :
    seqBayesLinearPostMean m₀ Γ₀ K Γₙ y =
      bayesLinearPostMean m₀ Γ₀ (stackedObsMatrix K) (blockDiagNoiseCov Γₙ) (stackedObsVec y) := by
  classical
  rw [bayesLinearPostMean_eq_mulVec_precision m₀ (stackedObsMatrix K) hΓ₀
      (posDef_blockDiagNoiseCov hΓₙ) (stackedObsVec y),
    ← seqBayesLinearPostCov_eq_stacked K hΓ₀ hΓₙ,
    transpose_stackedObsMatrix_mulVec_inv_blockDiagNoiseCov K hΓₙ y,
    ← seqBayesLinearPostMean_eq_mulVec_precision_sum m₀ K hΓ₀ hΓₙ y]
end BatchVsSequentialEquivalence
end MultiStageEquivalence

/-! ### 3. Measure-Theoretic Gaussian Bayes' Rule on `EuclideanSpace ℝ nx` -/

section GaussianBayesRule
variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- **Quadratic completion of squares for the linear-Gaussian negative log-joint potential**. -/
theorem bayesLinear_neg_log_joint_completion_of_squares (m₀ c : EuclideanSpace ℝ nx)
    {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef)
    (hΓₙ : Γₙ.PosDef) (y : EuclideanSpace ℝ ny) :
    2⁻¹ * ⟪y - K.toEuclideanLin c, Γₙ⁻¹.toEuclideanLin (y - K.toEuclideanLin c)⟫ +
        2⁻¹ * ⟪c - m₀, Γ₀⁻¹.toEuclideanLin (c - m₀)⟫ =
      2⁻¹ * ⟪c - bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y,
          (bayesLinearPostCov Γ₀ K Γₙ)⁻¹.toEuclideanLin
            (c - bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y)⟫ +
        2⁻¹ * ⟪y - K.toEuclideanLin m₀,
          (K * Γ₀ * Kᵀ + Γₙ)⁻¹.toEuclideanLin (y - K.toEuclideanLin m₀)⟫ := by
  set u := c - m₀; set d := y - K.toEuclideanLin m₀
  set S := K * Γ₀ * Kᵀ + Γₙ; set L := Γ₀ * Kᵀ * S⁻¹; set Γpost := bayesLinearPostCov Γ₀ K Γₙ
  have hS : S.PosDef := posDef_kalmanInnovCov K hΓ₀.posSemidef hΓₙ
  have hΓpost : Γpost.PosDef := posDef_bayesLinearPostCov K hΓ₀ hΓₙ
  have hyc : y - K.toEuclideanLin c = d - K.toEuclideanLin u := by simp only [u, d, map_sub]; abel
  have hcm : c - bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y = u - L.toEuclideanLin d := by
    rw [bayesLinearPostMeanEuclid_eq_add_toEuclideanLin]
    change c - (m₀ + L.toEuclideanLin d) = u - L.toEuclideanLin d; dsimp only [u]; abel
  have hPL : Γpost⁻¹ * L = Kᵀ * Γₙ⁻¹ := by
    have hL_eq : L = Γpost * Kᵀ * Γₙ⁻¹ := gain_eq_postCov_mul_inv K hΓ₀.posSemidef hΓₙ
    have hinv := Matrix.nonsing_inv_mul Γpost (Matrix.isUnit_iff_isUnit_det _ |>.mp hΓpost.isUnit)
    rw [hL_eq, Matrix.mul_assoc Γpost (Kᵀ) Γₙ⁻¹, ← Matrix.mul_assoc Γpost⁻¹ Γpost _, hinv,
      Matrix.one_mul]
  have hLT : Lᵀ = S⁻¹ * K * Γ₀ := by
    dsimp only [L]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hS.inv.isHermitian.isSymm.eq, hΓ₀.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hLPL : Lᵀ * Γpost⁻¹ * L + S⁻¹ = Γₙ⁻¹ := by
    have hSinv := Matrix.nonsing_inv_mul S (Matrix.isUnit_iff_isUnit_det _ |>.mp hS.isUnit)
    have hΓn_inv := Matrix.mul_nonsing_inv Γₙ (Matrix.isUnit_iff_isUnit_det _ |>.mp hΓₙ.isUnit)
    calc Lᵀ * Γpost⁻¹ * L + S⁻¹
        = Lᵀ * (Γpost⁻¹ * L) + S⁻¹ * (Γₙ * Γₙ⁻¹) := by
          rw [Matrix.mul_assoc Lᵀ Γpost⁻¹ L, hΓn_inv, Matrix.mul_one]
      _ = S⁻¹ * S * Γₙ⁻¹ := by
          rw [hPL, hLT]; dsimp only [S]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Γₙ⁻¹ := by rw [hSinv, Matrix.one_mul]
  have hLHS : ⟪d - K.toEuclideanLin u, Γₙ⁻¹.toEuclideanLin (d - K.toEuclideanLin u)⟫ +
        ⟪u, Γ₀⁻¹.toEuclideanLin u⟫ =
      ⟪u, Γpost⁻¹.toEuclideanLin u⟫ - 2 * ⟪u, (Kᵀ * Γₙ⁻¹).toEuclideanLin d⟫ +
        ⟪d, Γₙ⁻¹.toEuclideanLin d⟫ := by
    rw [inner_sub_symm_toEuclideanLin K hΓₙ.inv.isHermitian.isSymm d u,
      inv_bayesLinearPostCov_eq_precision K hΓ₀ hΓₙ, toEuclideanLin_add_apply, inner_add_right]
    ring
  have hRHS : ⟪u - L.toEuclideanLin d, Γpost⁻¹.toEuclideanLin (u - L.toEuclideanLin d)⟫ +
        ⟪d, S⁻¹.toEuclideanLin d⟫ =
      ⟪u, Γpost⁻¹.toEuclideanLin u⟫ - 2 * ⟪u, (Kᵀ * Γₙ⁻¹).toEuclideanLin d⟫ +
        ⟪d, Γₙ⁻¹.toEuclideanLin d⟫ := by
    have hLP : Lᵀ * Γpost⁻¹ = (Kᵀ * Γₙ⁻¹)ᵀ := by
      rw [← hPL, Matrix.transpose_mul Γpost⁻¹ L, hΓpost.inv.isHermitian.isSymm.eq]
    have hTP : ((Kᵀ * Γₙ⁻¹)ᵀ * L).toEuclideanLin d = (Lᵀ * Γpost⁻¹ * L).toEuclideanLin d := by
      rw [← hLP]
    have hcross : ⟪d, (Kᵀ * Γₙ⁻¹)ᵀ.toEuclideanLin u⟫ = ⟪u, (Kᵀ * Γₙ⁻¹).toEuclideanLin d⟫ := by
      rw [real_inner_comm, ← inner_toEuclideanLin_right (Kᵀ * Γₙ⁻¹) u d]
    have hqd : ⟪d, (Lᵀ * Γpost⁻¹ * L).toEuclideanLin d⟫ + ⟪d, S⁻¹.toEuclideanLin d⟫ =
        ⟪d, Γₙ⁻¹.toEuclideanLin d⟫ := by rw [← inner_add_right, ← toEuclideanLin_add_apply, hLPL]
    rw [inner_sub_symm_toEuclideanLin L hΓpost.inv.isHermitian.isSymm u d, hLP, hcross, hTP]
    linarith
  rw [hyc, hcm]; linarith [hLHS, hRHS]

/-- Unnormalized Bayes-tilted Gaussian measure identity: tilting `multivariateGaussian m₀ Γ₀` by
`c ↦ exp(-2⁻¹ * ⟪y - K c, Γₙ⁻¹ (y - K c)⟫)` produces the explicit positive partition multiple of
`multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y) (bayesLinearPostCov Γ₀ K Γₙ)`. -/
theorem withDensity_multivariateGaussian_bayesLinear_eq_smul (m₀ : EuclideanSpace ℝ nx)
    {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef)
    (hΓₙ : Γₙ.PosDef) (y : EuclideanSpace ℝ ny) :
    (multivariateGaussian m₀ Γ₀).withDensity (fun c ↦ ENNReal.ofReal
        (Real.exp (-2⁻¹ * ⟪y - K.toEuclideanLin c,
          Γₙ⁻¹.toEuclideanLin (y - K.toEuclideanLin c)⟫))) =
      ENNReal.ofReal
        (((bayesLinearPostCov Γ₀ K Γₙ).det / Γ₀.det) ^ ((1 : ℝ) / 2) *
          Real.exp (-2⁻¹ * ⟪y - K.toEuclideanLin m₀,
            (K * Γ₀ * Kᵀ + Γₙ)⁻¹.toEuclideanLin (y - K.toEuclideanLin m₀)⟫)) •
        multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y)
          (bayesLinearPostCov Γ₀ K Γₙ) := by
  set mpost := bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y
  set Γpost := bayesLinearPostCov Γ₀ K Γₙ; set S := K * Γ₀ * Kᵀ + Γₙ
  set qS := ⟪y - K.toEuclideanLin m₀, S⁻¹.toEuclideanLin (y - K.toEuclideanLin m₀)⟫
  set Z : ℝ := (Γpost.det / Γ₀.det) ^ ((1 : ℝ) / 2) * Real.exp (-2⁻¹ * qS)
  have hΓpost : Γpost.PosDef := posDef_bayesLinearPostCov K hΓ₀ hΓₙ
  have hdet₀ : 0 < Γ₀.det := hΓ₀.det_pos; have hdet_p : 0 < Γpost.det := hΓpost.det_pos
  have hZ_pos : 0 < Z := by dsimp only [Z]; positivity
  have hlik : Measurable (fun c : EuclideanSpace ℝ nx ↦ ENNReal.ofReal (Real.exp (-2⁻¹ *
      ⟪y - K.toEuclideanLin c, Γₙ⁻¹.toEuclideanLin (y - K.toEuclideanLin c)⟫))) := by fun_prop
  have hpt : ∀ c : EuclideanSpace ℝ nx,
      (multivariateGaussianPDF m₀ Γ₀ * fun c ↦ ENNReal.ofReal (Real.exp (-2⁻¹ *
        ⟪y - K.toEuclideanLin c, Γₙ⁻¹.toEuclideanLin (y - K.toEuclideanLin c)⟫))) c =
      ENNReal.ofReal Z * multivariateGaussianPDF mpost Γpost c := fun c ↦ by
    change multivariateGaussianPDF m₀ Γ₀ c * ENNReal.ofReal _ = _
    rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def]; dsimp only
    rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg m₀ Γ₀ c),
      ← ENNReal.ofReal_mul hZ_pos.le, multivariateGaussianPDFReal_def,
      multivariateGaussianPDFReal_def]; dsimp only; congr 1
    have hcs := bayesLinear_neg_log_joint_completion_of_squares m₀ c K hΓ₀ hΓₙ y
    have hexp : Real.exp (-⟪c - m₀, Γ₀⁻¹.toEuclideanLin (c - m₀)⟫ / 2) *
          Real.exp (-2⁻¹ * ⟪y - K.toEuclideanLin c,
            Γₙ⁻¹.toEuclideanLin (y - K.toEuclideanLin c)⟫) =
        Real.exp (-2⁻¹ * qS) *
          Real.exp (-⟪c - mpost, Γpost⁻¹.toEuclideanLin (c - mpost)⟫ / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      dsimp only [mpost, Γpost, S, qS] at hcs ⊢; linarith
    have hrpow : (Γpost.det / Γ₀.det) ^ ((1 : ℝ) / 2) * Γpost.det ^ (-(1 : ℝ) / 2) =
        Γ₀.det ^ (-(1 : ℝ) / 2) := by
      rw [Real.div_rpow hdet_p.le hdet₀.le, div_eq_mul_inv,
        mul_right_comm (Γpost.det ^ ((1 : ℝ) / 2)) _ _, ← Real.rpow_add hdet_p,
        show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul,
        ← Real.rpow_neg hdet₀.le]; congr 1; ring
    rw [mul_assoc (_ * _), hexp]; dsimp only [Z]; rw [← hrpow]; ring
  rw [multivariateGaussian_eq_withDensity hΓ₀ m₀,
    ← withDensity_mul volume (measurable_multivariateGaussianPDF m₀ Γ₀) hlik,
    multivariateGaussian_eq_withDensity hΓpost mpost]
  ext s hs; rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
    ← lintegral_const_mul _ (measurable_multivariateGaussianPDF mpost Γpost)]
  exact lintegral_congr hpt

/-- The unnormalized likelihood-tilted prior measure has strictly positive total mass. -/
theorem withDensity_multivariateGaussian_bayesLinear_univ_pos (m₀ : EuclideanSpace ℝ nx)
    {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef)
    (hΓₙ : Γₙ.PosDef) (y : EuclideanSpace ℝ ny) :
    0 < ((multivariateGaussian m₀ Γ₀).withDensity (fun c ↦ ENNReal.ofReal
      (Real.exp (-2⁻¹ * ⟪y - K.toEuclideanLin c,
        Γₙ⁻¹.toEuclideanLin (y - K.toEuclideanLin c)⟫)))) Set.univ := by
  have hdet₀ := hΓ₀.det_pos; have hdet_p := det_bayesLinearPostCov_pos K hΓ₀ hΓₙ
  rw [withDensity_multivariateGaussian_bayesLinear_eq_smul m₀ K hΓ₀ hΓₙ y,
    smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.ofReal_pos]; positivity

/-- The unnormalized likelihood-tilted prior measure has finite total mass (`≠ ⊤`). -/
theorem withDensity_multivariateGaussian_bayesLinear_univ_ne_top (m₀ : EuclideanSpace ℝ nx)
    {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef)
    (hΓₙ : Γₙ.PosDef) (y : EuclideanSpace ℝ ny) :
    ((multivariateGaussian m₀ Γ₀).withDensity (fun c ↦ ENNReal.ofReal
      (Real.exp (-2⁻¹ * ⟪y - K.toEuclideanLin c,
        Γₙ⁻¹.toEuclideanLin (y - K.toEuclideanLin c)⟫)))) Set.univ ≠ (⊤ : ℝ≥0∞) := by
  rw [withDensity_multivariateGaussian_bayesLinear_eq_smul m₀ K hΓ₀ hΓₙ y,
    smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_ne_top

/-- **Measure-theoretic Gaussian Bayes' rule on `EuclideanSpace ℝ nx`**: normalizing the
likelihood-tilted prior measure by its finite positive total mass yields
`multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y) (bayesLinearPostCov Γ₀ K Γₙ)`. -/
theorem inv_univ_smul_withDensity_multivariateGaussian_bayesLinear (m₀ : EuclideanSpace ℝ nx)
    {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef)
    (hΓₙ : Γₙ.PosDef) (y : EuclideanSpace ℝ ny) :
    let ν := (multivariateGaussian m₀ Γ₀).withDensity (fun c ↦ ENNReal.ofReal
      (Real.exp (-2⁻¹ * ⟪y - K.toEuclideanLin c,
        Γₙ⁻¹.toEuclideanLin (y - K.toEuclideanLin c)⟫)))
    (ν Set.univ)⁻¹ • ν = multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y)
      (bayesLinearPostCov Γ₀ K Γₙ) := by
  intro ν
  have hpos := (withDensity_multivariateGaussian_bayesLinear_univ_pos m₀ K hΓ₀ hΓₙ y).ne'
  have hfin := withDensity_multivariateGaussian_bayesLinear_univ_ne_top m₀ K hΓ₀ hΓₙ y
  set c : ℝ≥0∞ := ENNReal.ofReal (((bayesLinearPostCov Γ₀ K Γₙ).det / Γ₀.det) ^ ((1 : ℝ) / 2) *
    Real.exp (-2⁻¹ * ⟪y - K.toEuclideanLin m₀,
      (K * Γ₀ * Kᵀ + Γₙ)⁻¹.toEuclideanLin (y - K.toEuclideanLin m₀)⟫))
  have hsmul : ν = c • multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y)
      (bayesLinearPostCov Γ₀ K Γₙ) :=
    withDensity_multivariateGaussian_bayesLinear_eq_smul m₀ K hΓ₀ hΓₙ y
  have huniv : c = ν Set.univ := by rw [hsmul, smul_apply, measure_univ, smul_eq_mul, mul_one]
  nth_rw 2 [hsmul]; rw [huniv, smul_smul, ENNReal.inv_mul_cancel hpos hfin, one_smul]
end GaussianBayesRule

/-! ### 4. Bayesian $A$-Optimality, $D$-Optimality, and Expected Information Gain -/

section OptimalityCriteria
section AOptimality
variable {nw nx ny : Type*} [Fintype nw] [Fintype nx]

/-- Bayesian $A$-optimality criterion $\Psi_A(A, P) = \mathrm{tr}(A P A^\top)$. -/
def bayesAOptCriterion (A : Matrix nw nx ℝ) (P : Matrix nx nx ℝ) : ℝ := (A * P * Aᵀ).trace

/-- Definitional unfolding of `bayesAOptCriterion A P`. -/
lemma bayesAOptCriterion_def (A : Matrix nw nx ℝ) (P : Matrix nx nx ℝ) :
    bayesAOptCriterion A P = (A * P * Aᵀ).trace := rfl

/-- `bayesAOptCriterion 0 P = 0`. -/
@[simp, grind =] lemma bayesAOptCriterion_zero_left (P : Matrix nx nx ℝ) :
    bayesAOptCriterion (0 : Matrix nw nx ℝ) P = 0 := by simp [bayesAOptCriterion_def]

/-- `bayesAOptCriterion A 0 = 0`. -/
@[simp, grind =] lemma bayesAOptCriterion_zero_right (A : Matrix nw nx ℝ) :
    bayesAOptCriterion A (0 : Matrix nx nx ℝ) = 0 := by simp [bayesAOptCriterion_def]

/-- At `A = 1`, `bayesAOptCriterion 1 P = P.trace`. -/
@[simp, grind =] lemma bayesAOptCriterion_one_left [DecidableEq nx] (P : Matrix nx nx ℝ) :
    bayesAOptCriterion (1 : Matrix nx nx ℝ) P = P.trace := by simp [bayesAOptCriterion_def]

/-- Nonnegativity `0 ≤ bayesAOptCriterion A P` whenever `P.PosSemidef`. -/
theorem bayesAOptCriterion_nonneg (A : Matrix nw nx ℝ) {P : Matrix nx nx ℝ} (hP : P.PosSemidef) :
    0 ≤ bayesAOptCriterion A P := by
  rw [bayesAOptCriterion_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (hP.mul_mul_conjTranspose_same A).trace_nonneg

/-- Loewner monotonicity of `bayesAOptCriterion`: if `(P₂ - P₁).PosSemidef`, then
`bayesAOptCriterion A P₁ ≤ bayesAOptCriterion A P₂`. -/
theorem bayesAOptCriterion_mono (A : Matrix nw nx ℝ) {P₁ P₂ : Matrix nx nx ℝ}
    (h : (P₂ - P₁).PosSemidef) : bayesAOptCriterion A P₁ ≤ bayesAOptCriterion A P₂ := by
  have hsub : bayesAOptCriterion A P₂ - bayesAOptCriterion A P₁ =
      bayesAOptCriterion A (P₂ - P₁) := by
    simp only [bayesAOptCriterion_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  linarith [bayesAOptCriterion_nonneg A h]

/-- Conditioning never increases the Bayesian $A$-optimality risk. -/
theorem bayesAOptCriterion_bayesLinearPostCov_le [Fintype ny] [DecidableEq ny]
    (A : Matrix nw nx ℝ) {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ}
    (hΓ₀ : Γ₀.PosSemidef) (hΓₙ : Γₙ.PosDef) :
    bayesAOptCriterion A (bayesLinearPostCov Γ₀ K Γₙ) ≤ bayesAOptCriterion A Γ₀ :=
  bayesAOptCriterion_mono A (posSemidef_sub_bayesLinearPostCov K hΓ₀ hΓₙ)
end AOptimality

section ExpectedWeightedSquaredError
variable {nw nx ny : Type*} [Fintype nw] [Fintype nx] [DecidableEq nx] [Fintype ny]
  [DecidableEq ny]

/-- **Expected weighted squared error identity**: under the joint prior-and-noise Gaussian law
`(multivariateGaussian m₀ Γ₀).prod (multivariateGaussian 0 Γₙ)` (`Γ₀.PosDef`, `Γₙ.PosDef`), the
expected squared norm of the `A`-weighted posterior error equals
`bayesAOptCriterion A (bayesLinearPostCov Γ₀ K Γₙ)`. -/
theorem integral_norm_sq_bayesLinearPostMeanEuclid_eq_bayesAOptCriterion
    (A : Matrix nw nx ℝ) (m₀ : EuclideanSpace ℝ nx) {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ)
    {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) :
    ∫ p, ‖A.toEuclideanLin
        (p.1 - bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ (K.toEuclideanLin p.1 + p.2))‖ ^ 2
      ∂((multivariateGaussian m₀ Γ₀).prod (multivariateGaussian (0 : EuclideanSpace ℝ ny) Γₙ)) =
      bayesAOptCriterion A (bayesLinearPostCov Γ₀ K Γₙ) := by
  classical
  set L : Matrix nx ny ℝ := kalmanFilterGain K Γₙ Γ₀
  set M₁ : Matrix nw nx ℝ := A * (1 - L * K); set M₂ : Matrix nw ny ℝ := -(A * L)
  let g : EuclideanSpace ℝ nx × EuclideanSpace ℝ ny → EuclideanSpace ℝ nw :=
    fun p ↦ (M₁.toEuclideanLin p.1 + (-M₁.toEuclideanLin m₀)) + (M₂.toEuclideanLin p.2 + 0)
  have herr : (fun p : EuclideanSpace ℝ nx × EuclideanSpace ℝ ny ↦ A.toEuclideanLin
        (p.1 - bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ (K.toEuclideanLin p.1 + p.2))) = g := by
    funext ⟨c, ε⟩; rw [bayesLinearPostMeanEuclid_eq_add_toEuclideanLin, ← kalmanFilterGain_def]
    change A.toEuclideanLin
      (c - (m₀ + L.toEuclideanLin (K.toEuclideanLin c + ε - K.toEuclideanLin m₀))) = g (c, ε)
    have hsub : K.toEuclideanLin c + ε - K.toEuclideanLin m₀ = K.toEuclideanLin (c - m₀) + ε := by
      rw [map_sub]; abel
    have h1 : c - (m₀ + ((L * K).toEuclideanLin (c - m₀) + L.toEuclideanLin ε)) =
        (1 - L * K).toEuclideanLin (c - m₀) - L.toEuclideanLin ε := by
      rw [toEuclideanLin_sub_apply, toEuclideanLin_one_apply]; abel
    have hM₂ : M₂.toEuclideanLin ε = -(A * L).toEuclideanLin ε := by dsimp only [M₂]; ext i; simp
    rw [hsub, map_add, ← toEuclideanLin_mul_apply L K, h1, map_sub,
      ← toEuclideanLin_mul_apply A (1 - L * K), ← toEuclideanLin_mul_apply A L]
    dsimp only [g, M₁]; rw [hM₂, map_sub]; abel
  have hcov_sum : M₁ * Γ₀ * M₁ᵀ + M₂ * Γₙ * M₂ᵀ = A * bayesLinearPostCov Γ₀ K Γₙ * Aᵀ := by
    rw [bayesLinearPostCov_eq_kalmanMeasUpdateCov,
      kalmanMeasUpdateCov_eq_joseph K hΓ₀.posSemidef hΓₙ]; dsimp only [M₁, M₂, L]
    simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hpush : ((multivariateGaussian m₀ Γ₀).prod (multivariateGaussian 0 Γₙ)).map g =
      multivariateGaussian 0 (A * bayesLinearPostCov Γ₀ K Γₙ * Aᵀ) := by
    simpa [g, hcov_sum] using map_prod_affine_add_multivariateGaussian m₀ hΓ₀.posSemidef
      hΓₙ.posSemidef M₁ M₂ (-M₁.toEuclideanLin m₀)
  have hpsd : (A * bayesLinearPostCov Γ₀ K Γₙ * Aᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_bayesLinearPostCov K hΓ₀.posSemidef hΓₙ).mul_mul_conjTranspose_same A
  have hm := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian 0 (A * bayesLinearPostCov Γ₀ K Γₙ * Aᵀ)) IsGaussian.memLp_two_id 0
  rw [integral_id_multivariateGaussian, sub_zero, norm_zero, sq, mul_zero, zero_add,
    covMatrix_multivariateGaussian 0 hpsd] at hm
  simp only [sub_zero] at hm
  have hmap_int : ∫ p, ‖g p‖ ^ 2 ∂((multivariateGaussian m₀ Γ₀).prod
        (multivariateGaussian 0 Γₙ)) =
      ∫ x, ‖x‖ ^ 2 ∂(((multivariateGaussian m₀ Γ₀).prod (multivariateGaussian 0 Γₙ)).map g) :=
    (integral_map (by fun_prop : Measurable g).aemeasurable
      (f := fun x : EuclideanSpace ℝ nw ↦ ‖x‖ ^ 2) (by fun_prop)).symm
  rw [congr_arg (fun h p ↦ ‖h p‖ ^ 2) herr, hmap_int, hpush, hm, bayesAOptCriterion_def]
end ExpectedWeightedSquaredError

section DOptimalityAndEIG
variable {nx ny : Type*} [Fintype nx] [DecidableEq nx]

/-- Bayesian $D$-optimality log-determinant functional $\Psi_D(P) = \log \det P$. -/
noncomputable def bayesDOptCriterion (P : Matrix nx nx ℝ) : ℝ := Real.log P.det

/-- Definitional unfolding of `bayesDOptCriterion P`. -/
lemma bayesDOptCriterion_def (P : Matrix nx nx ℝ) : bayesDOptCriterion P = Real.log P.det := rfl

/-- At `P = 1`, `bayesDOptCriterion 1 = 0`. -/
@[simp, grind =] lemma bayesDOptCriterion_one : bayesDOptCriterion (1 : Matrix nx nx ℝ) = 0 := by
  simp [bayesDOptCriterion_def]

/-- Bayesian expected information gain $\frac{1}{2}(\log \det \Gamma_0 - \Psi_D(P))$. -/
noncomputable def bayesExpectedInfoGain (Γ₀ P : Matrix nx nx ℝ) : ℝ :=
  2⁻¹ * (Real.log Γ₀.det - bayesDOptCriterion P)

/-- Definitional unfolding of `bayesExpectedInfoGain Γ₀ P`. -/
lemma bayesExpectedInfoGain_def (Γ₀ P : Matrix nx nx ℝ) :
    bayesExpectedInfoGain Γ₀ P = 2⁻¹ * (Real.log Γ₀.det - bayesDOptCriterion P) := rfl

/-- When `P = Γ₀`, `bayesExpectedInfoGain Γ₀ Γ₀ = 0`. -/
@[simp, grind =] lemma bayesExpectedInfoGain_self (Γ₀ : Matrix nx nx ℝ) :
    bayesExpectedInfoGain Γ₀ Γ₀ = 0 := by simp [bayesExpectedInfoGain_def, bayesDOptCriterion_def]

/-- Ratio form `bayesExpectedInfoGain Γ₀ P = 2⁻¹ * Real.log (Γ₀.det / P.det)` when `Γ₀.det ≠ 0`
and `P.det ≠ 0`. -/
theorem bayesExpectedInfoGain_eq_half_log_div {Γ₀ P : Matrix nx nx ℝ} (hΓ₀ : Γ₀.det ≠ 0)
    (hP : P.det ≠ 0) : bayesExpectedInfoGain Γ₀ P = 2⁻¹ * Real.log (Γ₀.det / P.det) := by
  rw [bayesExpectedInfoGain_def, bayesDOptCriterion_def, Real.log_div hΓ₀ hP]

/-- `bayesDOptCriterion` is strictly concave on `{P | P.PosDef}`. -/
theorem strictConcaveOn_bayesDOptCriterion_posDef :
    StrictConcaveOn ℝ {P : Matrix nx nx ℝ | P.PosDef} bayesDOptCriterion :=
  Matrix.strictConcaveOn_log_det_posDef

/-- For any fixed prior `Γ₀`, `P ↦ bayesExpectedInfoGain Γ₀ P` is strictly convex on
`{P | P.PosDef}`. -/
theorem strictConvexOn_bayesExpectedInfoGain_posDef (Γ₀ : Matrix nx nx ℝ) :
    StrictConvexOn ℝ {P : Matrix nx nx ℝ | P.PosDef} (bayesExpectedInfoGain Γ₀) := by
  refine ⟨strictConcaveOn_bayesDOptCriterion_posDef.1,
    fun P₁ hP₁ P₂ hP₂ hne a b ha hb hab ↦ ?_⟩
  have hlt := Matrix.log_det_convex_combination_gt hP₁ hP₂ hne ha hb hab
  have hconst : (a + b) * Real.log Γ₀.det = Real.log Γ₀.det := by rw [hab, one_mul]
  simp only [bayesExpectedInfoGain_def, bayesDOptCriterion_def, smul_eq_mul]; linarith

section OperatorNormFDeriv
open scoped Matrix.Norms.Operator
/-- Fréchet derivative of `bayesDOptCriterion` at a positive-definite covariance matrix `P`. -/
theorem hasFDerivAt_bayesDOptCriterion_of_posDef {P : Matrix nx nx ℝ} (hP : P.PosDef) :
    HasFDerivAt bayesDOptCriterion
      ((⟨Matrix.traceLinearMap nx ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix nx nx ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix nx nx ℝ) P⁻¹)) P :=
  Matrix.hasFDerivAt_log_det_of_posDef hP
end OperatorNormFDeriv

variable [Fintype ny] [DecidableEq ny]

/-- Nonnegativity `0 ≤ bayesExpectedInfoGain Γ₀ (bayesLinearPostCov Γ₀ K Γₙ)` when `Γ₀.PosDef`
and `Γₙ.PosDef`. -/
theorem bayesExpectedInfoGain_bayesLinearPostCov_nonneg {Γ₀ : Matrix nx nx ℝ}
    (K : Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) :
    0 ≤ bayesExpectedInfoGain Γ₀ (bayesLinearPostCov Γ₀ K Γₙ) := by
  have hlog := Real.log_le_log (det_bayesLinearPostCov_pos K hΓ₀ hΓₙ)
    (det_bayesLinearPostCov_le K hΓ₀.posSemidef hΓₙ)
  rw [bayesExpectedInfoGain_def, bayesDOptCriterion_def]; linarith

/-- Marginal data law identity: under `(multivariateGaussian m₀ Γ₀).prod
(multivariateGaussian 0 Γₙ)` (`Γ₀.PosSemidef`, `Γₙ.PosSemidef`), the pushforward along
`(c, ε) ↦ K c + ε` equals `multivariateGaussian (K.toEuclideanLin m₀) (K * Γ₀ * Kᵀ + Γₙ)`. -/
theorem map_add_obs_multivariateGaussian_prod (m₀ : EuclideanSpace ℝ nx) {Γ₀ : Matrix nx nx ℝ}
    (K : Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosSemidef) (hΓₙ : Γₙ.PosSemidef) :
    ((multivariateGaussian m₀ Γ₀).prod (multivariateGaussian (0 : EuclideanSpace ℝ ny) Γₙ)).map
        (fun p ↦ K.toEuclideanLin p.1 + p.2) =
      multivariateGaussian (K.toEuclideanLin m₀) (K * Γ₀ * Kᵀ + Γₙ) := by
  have h := map_prod_affine_add_multivariateGaussian m₀ hΓ₀ hΓₙ K (1 : Matrix ny ny ℝ) 0
  have hf : (fun p : EuclideanSpace ℝ nx × EuclideanSpace ℝ ny ↦ K.toEuclideanLin p.1 + p.2) =
      fun p ↦ (K.toEuclideanLin p.1 + 0) + ((1 : Matrix ny ny ℝ).toEuclideanLin p.2 + 0) := by
    funext ⟨c, ε⟩; rw [add_zero, add_zero, toEuclideanLin_one_apply]
  simpa only [hf, add_zero, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] using h

private lemma toReal_klDiv_bayesLinearPost_eq (m₀ : EuclideanSpace ℝ nx) {Γ₀ : Matrix nx nx ℝ}
    (K : Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef)
    (y : EuclideanSpace ℝ ny) :
    (InformationTheory.klDiv (multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y)
          (bayesLinearPostCov Γ₀ K Γₙ)) (multivariateGaussian m₀ Γ₀)).toReal =
      2⁻¹ * ((Real.log (Γ₀.det / (bayesLinearPostCov Γ₀ K Γₙ).det) - (Fintype.card nx : ℝ) +
          (Γ₀⁻¹ * bayesLinearPostCov Γ₀ K Γₙ).trace) +
        ⟪y - K.toEuclideanLin m₀, ((Γ₀ * Kᵀ * (K * Γ₀ * Kᵀ + Γₙ)⁻¹)ᵀ * Γ₀⁻¹ *
          (Γ₀ * Kᵀ * (K * Γ₀ * Kᵀ + Γₙ)⁻¹)).toEuclideanLin (y - K.toEuclideanLin m₀)⟫) := by
  set L := Γ₀ * Kᵀ * (K * Γ₀ * Kᵀ + Γₙ)⁻¹
  rw [InformationTheory.toReal_klDiv_multivariateGaussian _ m₀
    (posDef_bayesLinearPostCov K hΓ₀ hΓₙ) hΓ₀]
  have hdiff : m₀ - bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y =
      -L.toEuclideanLin (y - K.toEuclideanLin m₀) := by
    rw [bayesLinearPostMeanEuclid_eq_add_toEuclideanLin]
    change m₀ - (m₀ + L.toEuclideanLin (y - K.toEuclideanLin m₀)) = _; abel
  rw [hdiff, map_neg, inner_neg_left, inner_neg_right, neg_neg,
    inner_toEuclideanLin_comp L Γ₀⁻¹ (y - K.toEuclideanLin m₀), add_assoc]

/-- Integrability of the posterior-to-prior Kullback–Leibler divergence under the marginal
observation law `multivariateGaussian (K.toEuclideanLin m₀) (K * Γ₀ * Kᵀ + Γₙ)`. -/
theorem integrable_toReal_klDiv_bayesLinearPost (m₀ : EuclideanSpace ℝ nx) {Γ₀ : Matrix nx nx ℝ}
    (K : Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) :
    Integrable (fun y ↦ (InformationTheory.klDiv (multivariateGaussian
        (bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y) (bayesLinearPostCov Γ₀ K Γₙ))
        (multivariateGaussian m₀ Γ₀)).toReal)
      (multivariateGaussian (K.toEuclideanLin m₀) (K * Γ₀ * Kᵀ + Γₙ)) := by
  rw [funext (toReal_klDiv_bayesLinearPost_eq m₀ K hΓ₀ hΓₙ)]
  exact ((integrable_const _).add
    (InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two IsGaussian.memLp_two_id _
      (K.toEuclideanLin m₀))).const_mul _

/-- **Expected Kullback–Leibler information gain identity**: under the marginal observation law
`P_marg = multivariateGaussian (K.toEuclideanLin m₀) (K * Γ₀ * Kᵀ + Γₙ)` (`Γ₀.PosDef`, `Γₙ.PosDef`),
the expected posterior-to-prior Kullback–Leibler divergence equals
`bayesExpectedInfoGain Γ₀ (bayesLinearPostCov Γ₀ K Γₙ)`. -/
theorem integral_toReal_klDiv_bayesLinearPost_eq_bayesExpectedInfoGain
    (m₀ : EuclideanSpace ℝ nx) {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ) {Γₙ : Matrix ny ny ℝ}
    (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) :
    ∫ y, (InformationTheory.klDiv
        (multivariateGaussian (bayesLinearPostMeanEuclid m₀ Γ₀ K Γₙ y)
          (bayesLinearPostCov Γ₀ K Γₙ))
        (multivariateGaussian m₀ Γ₀)).toReal
      ∂(multivariateGaussian (K.toEuclideanLin m₀) (K * Γ₀ * Kᵀ + Γₙ)) =
      bayesExpectedInfoGain Γ₀ (bayesLinearPostCov Γ₀ K Γₙ) := by
  set Γpost := bayesLinearPostCov Γ₀ K Γₙ; set S := K * Γ₀ * Kᵀ + Γₙ; set L := Γ₀ * Kᵀ * S⁻¹
  set P_marg := multivariateGaussian (K.toEuclideanLin m₀) S
  have hΓpost : Γpost.PosDef := posDef_bayesLinearPostCov K hΓ₀ hΓₙ
  have hS : S.PosDef := posDef_kalmanInnovCov K hΓ₀.posSemidef hΓₙ
  have hB_herm : (Lᵀ * Γ₀⁻¹ * L).IsHermitian := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial L]
    exact (hΓ₀.inv.posSemidef.conjTranspose_mul_mul_same L).isHermitian
  have hquad_int := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
    (P := P_marg) IsGaussian.memLp_two_id (Lᵀ * Γ₀⁻¹ * L) (K.toEuclideanLin m₀)
  have hquad_eval : ∫ y, ⟪y - K.toEuclideanLin m₀,
      (Lᵀ * Γ₀⁻¹ * L).toEuclideanLin (y - K.toEuclideanLin m₀)⟫ ∂P_marg =
      (Lᵀ * Γ₀⁻¹ * L * S).trace := by
    rw [InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id
      hB_herm (K.toEuclideanLin m₀), integral_id_multivariateGaussian,
      covMatrix_multivariateGaussian _ hS.posSemidef, sub_self, map_zero, inner_zero_right,
      add_zero]
  have hΓ₀_inv_l := Matrix.nonsing_inv_mul Γ₀ (Matrix.isUnit_iff_isUnit_det _ |>.mp hΓ₀.isUnit)
  have hΓ₀_inv_r := Matrix.mul_nonsing_inv Γ₀ (Matrix.isUnit_iff_isUnit_det _ |>.mp hΓ₀.isUnit)
  have hS_inv_l := Matrix.nonsing_inv_mul S (Matrix.isUnit_iff_isUnit_det _ |>.mp hS.isUnit)
  have hLT : Lᵀ = S⁻¹ * K * Γ₀ := by
    dsimp only [L]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hS.inv.isHermitian.isSymm.eq, hΓ₀.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have htr₁ : (Γ₀⁻¹ * Γpost).trace = (Fintype.card nx : ℝ) - (Kᵀ * S⁻¹ * K * Γ₀).trace := by
    have hmul : Γ₀⁻¹ * Γpost = 1 - Kᵀ * S⁻¹ * K * Γ₀ := by
      dsimp only [Γpost]; rw [bayesLinearPostCov_def, Matrix.mul_sub, hΓ₀_inv_l]; congr 1
      change Γ₀⁻¹ * (Γ₀ * Kᵀ * S⁻¹ * K * Γ₀) = Kᵀ * S⁻¹ * K * Γ₀
      simp only [← Matrix.mul_assoc, hΓ₀_inv_l, Matrix.one_mul]
    rw [hmul, Matrix.trace_sub, Matrix.trace_one]
  have htr₂ : (Lᵀ * Γ₀⁻¹ * L * S).trace = (Kᵀ * S⁻¹ * K * Γ₀).trace := by
    have hmul : Lᵀ * Γ₀⁻¹ * L * S = (S⁻¹ * K * Γ₀) * Kᵀ := by
      dsimp only [L]; rw [hLT]
      calc S⁻¹ * K * Γ₀ * Γ₀⁻¹ * (Γ₀ * Kᵀ * S⁻¹) * S
          = S⁻¹ * K * (Γ₀ * Γ₀⁻¹) * Γ₀ * Kᵀ * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
        _ = (S⁻¹ * K * Γ₀) * Kᵀ := by rw [hΓ₀_inv_r, hS_inv_l, Matrix.mul_one, Matrix.mul_one]
    rw [hmul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [funext (toReal_klDiv_bayesLinearPost_eq m₀ K hΓ₀ hΓₙ), integral_const_mul,
    integral_add (integrable_const _) hquad_int, integral_const, probReal_univ, one_smul,
    hquad_eval, htr₁, htr₂,
    bayesExpectedInfoGain_eq_half_log_div hΓ₀.det_pos.ne' hΓpost.det_pos.ne']
  ring
end DOptimalityAndEIG
end OptimalityCriteria

/-! ### 5. Smoothness, Observation Symmetries, and Concrete `Fin 2` Witnesses -/

section SmoothnessAndInvariances
section Smoothness
open scoped Matrix.Norms.Elementwise
variable {E nw nx ny : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype nw] [Fintype nx] [Fintype ny] [DecidableEq ny] {n : ℕ∞ω}

private lemma contDiff_matrix_entry {l m : Type*} [Fintype l] [Fintype m]
    {f : E → Matrix l m ℝ} (hf : ContDiff ℝ n f) (i : l) (j : m) :
    ContDiff ℝ n (fun ξ ↦ f ξ i j) := (contDiff_pi.mp ((contDiff_pi.mp hf) i)) j

private lemma contDiff_matrix_transpose {l m : Type*} [Fintype l] [Fintype m]
    {f : E → Matrix l m ℝ} (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun ξ ↦ (f ξ)ᵀ) :=
  contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_matrix_entry hf j i

private lemma contDiff_matrix_det {m : Type*} [Fintype m] [DecidableEq m]
    {f : E → Matrix m m ℝ} (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun ξ ↦ (f ξ).det) := by
  have heq : (fun ξ ↦ (f ξ).det) = fun ξ ↦
      ∑ σ : Equiv.Perm m, (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : m, f ξ (σ i) i) := by
    funext ξ; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]; exact ContDiff.sum fun σ _ ↦
    contDiff_const.mul (contDiff_prod fun i _ ↦ contDiff_matrix_entry hf (σ i) i)

private lemma contDiff_matrix_inv_of_det_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {f : E → Matrix m m ℝ} (hf : ContDiff ℝ n f) (hdet : ∀ ξ, (f ξ).det ≠ 0) :
    ContDiff ℝ n (fun ξ ↦ (f ξ)⁻¹) := by
  have hadj : ContDiff ℝ n (fun ξ ↦ (f ξ).adjugate) := by
    refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
    simp only [Matrix.adjugate_apply]
    refine contDiff_matrix_det (contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun c ↦ ?_)
    simp only [Matrix.updateRow_apply]
    by_cases hrj : r = j
    · simp only [hrj, ↓reduceIte]; exact contDiff_const
    · simp only [hrj, ↓reduceIte]; exact contDiff_matrix_entry hf r c
  have heq : (fun ξ ↦ (f ξ)⁻¹) = fun ξ ↦ ((f ξ).det)⁻¹ • (f ξ).adjugate := by
    funext ξ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]; exact ((contDiff_matrix_det hf).inv hdet).smul hadj

/-- Smoothness ($C^n$) of `ξ ↦ bayesLinearPostCov Γ₀ (K ξ) Γₙ` whenever `ContDiff ℝ n K`,
`Γ₀.PosDef`, and `Γₙ.PosDef`. -/
theorem contDiff_bayesLinearPostCov {Γ₀ : Matrix nx nx ℝ} {K : E → Matrix ny nx ℝ}
    {Γₙ : Matrix ny ny ℝ} (hK : ContDiff ℝ n K) (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) :
    ContDiff ℝ n (fun ξ ↦ bayesLinearPostCov Γ₀ (K ξ) Γₙ) := by
  have hKT := contDiff_matrix_transpose hK
  have hΓ₀c : ContDiff ℝ n (fun _ : E ↦ Γ₀) := contDiff_const
  have hΓₙc : ContDiff ℝ n (fun _ : E ↦ Γₙ) := contDiff_const
  have hS := ((hK.matrix_mul hΓ₀c).matrix_mul hKT).add hΓₙc
  have hSinv := contDiff_matrix_inv_of_det_ne_zero hS fun ξ ↦
    (posDef_kalmanInnovCov (K ξ) hΓ₀.posSemidef hΓₙ).det_pos.ne'
  simp only [bayesLinearPostCov_def]
  exact hΓ₀c.sub ((((hΓ₀c.matrix_mul hKT).matrix_mul hSinv).matrix_mul hK).matrix_mul hΓ₀c)

/-- Smoothness ($C^n$) of `ξ ↦ bayesAOptCriterion A (bayesLinearPostCov Γ₀ (K ξ) Γₙ)` whenever
`ContDiff ℝ n K`, `Γ₀.PosDef`, and `Γₙ.PosDef`. -/
theorem contDiff_bayesAOptCriterion_bayesLinearPostCov (A : Matrix nw nx ℝ)
    {Γ₀ : Matrix nx nx ℝ} {K : E → Matrix ny nx ℝ} {Γₙ : Matrix ny ny ℝ} (hK : ContDiff ℝ n K)
    (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) :
    ContDiff ℝ n (fun ξ ↦ bayesAOptCriterion A (bayesLinearPostCov Γ₀ (K ξ) Γₙ)) := by
  have hAc : ContDiff ℝ n (fun _ : E ↦ A) := contDiff_const
  have hATc : ContDiff ℝ n (fun _ : E ↦ Aᵀ) := contDiff_const
  have hM := (hAc.matrix_mul (contDiff_bayesLinearPostCov hK hΓ₀ hΓₙ)).matrix_mul hATc
  simp only [bayesAOptCriterion_def, Matrix.trace, Matrix.diag_apply]
  exact ContDiff.sum fun i _ ↦ contDiff_matrix_entry hM i i

/-- Smoothness ($C^n$) of `ξ ↦ bayesDOptCriterion (bayesLinearPostCov Γ₀ (K ξ) Γₙ)` whenever
`ContDiff ℝ n K`, `Γ₀.PosDef`, and `Γₙ.PosDef`. -/
theorem contDiff_bayesDOptCriterion_bayesLinearPostCov [DecidableEq nx] {Γ₀ : Matrix nx nx ℝ}
    {K : E → Matrix ny nx ℝ} {Γₙ : Matrix ny ny ℝ} (hK : ContDiff ℝ n K) (hΓ₀ : Γ₀.PosDef)
    (hΓₙ : Γₙ.PosDef) :
    ContDiff ℝ n (fun ξ ↦ bayesDOptCriterion (bayesLinearPostCov Γ₀ (K ξ) Γₙ)) := by
  simp only [bayesDOptCriterion_def]
  exact (contDiff_matrix_det (contDiff_bayesLinearPostCov hK hΓ₀ hΓₙ)).log fun ξ ↦
    (det_bayesLinearPostCov_pos (K ξ) hΓ₀ hΓₙ).ne'

/-- Smoothness ($C^n$) of `ξ ↦ bayesExpectedInfoGain Γ₀ (bayesLinearPostCov Γ₀ (K ξ) Γₙ)` whenever
`ContDiff ℝ n K`, `Γ₀.PosDef`, and `Γₙ.PosDef`. -/
theorem contDiff_bayesExpectedInfoGain_bayesLinearPostCov [DecidableEq nx] {Γ₀ : Matrix nx nx ℝ}
    {K : E → Matrix ny nx ℝ} {Γₙ : Matrix ny ny ℝ} (hK : ContDiff ℝ n K) (hΓ₀ : Γ₀.PosDef)
    (hΓₙ : Γₙ.PosDef) :
    ContDiff ℝ n (fun ξ ↦ bayesExpectedInfoGain Γ₀ (bayesLinearPostCov Γ₀ (K ξ) Γₙ)) := by
  simp only [bayesExpectedInfoGain_def]
  exact contDiff_const.mul
    (contDiff_const.sub (contDiff_bayesDOptCriterion_bayesLinearPostCov hK hΓ₀ hΓₙ))
end Smoothness

section Invariances
variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq ny]

/-- Sign-reversal invariance `bayesLinearPostCov Γ₀ (-K) Γₙ = bayesLinearPostCov Γ₀ K Γₙ`. -/
@[simp] theorem bayesLinearPostCov_neg (Γ₀ : Matrix nx nx ℝ) (K : Matrix ny nx ℝ)
    (Γₙ : Matrix ny ny ℝ) : bayesLinearPostCov Γ₀ (-K) Γₙ = bayesLinearPostCov Γ₀ K Γₙ := by
  simp [bayesLinearPostCov_def]

/-- Block-row sign-flip invariance of the multi-stage stacked posterior covariance whenever
`∀ j, (s j : ℝ) ^ 2 = 1`. -/
theorem bayesLinearPostCov_stackedObsMatrix_smul (Γ₀ : Matrix nx nx ℝ) {k : ℕ}
    (K : Fin k → Matrix ny nx ℝ) (Γₙ : Fin k → Matrix ny ny ℝ) {s : Fin k → ℝ}
    (hs : ∀ j : Fin k, (s j : ℝ) ^ 2 = 1) :
    bayesLinearPostCov Γ₀ (stackedObsMatrix (fun j ↦ s j • K j)) (blockDiagNoiseCov Γₙ) =
      bayesLinearPostCov Γ₀ (stackedObsMatrix K) (blockDiagNoiseCov Γₙ) := by
  set D : Matrix (Fin k × ny) (Fin k × ny) ℝ := Matrix.diagonal fun p ↦ s p.1
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext p₁ p₂
    by_cases hp : p₁ = p₂
    · subst hp; simp [← sq, hs p₁.1]
    · simp [hp]
  have hDT : Dᵀ = D := Matrix.diagonal_transpose _
  have hD_inv : D⁻¹ = D := Matrix.inv_eq_right_inv hDD
  have hstack : stackedObsMatrix (fun j ↦ s j • K j) = D * stackedObsMatrix K := by
    ext p l; simp [D, Matrix.diagonal_mul, stackedObsMatrix_apply]
  have hB : D * blockDiagNoiseCov Γₙ * D = blockDiagNoiseCov Γₙ := by
    ext p₁ p₂; simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, blockDiagNoiseCov_apply]
    by_cases hj : p₁.1 = p₂.1
    · simp only [hj, ↓reduceIte]
      calc s p₂.1 * Γₙ p₂.1 p₁.2 p₂.2 * s p₂.1
          = (s p₂.1 ^ 2) * Γₙ p₂.1 p₁.2 p₂.2 := by ring
        _ = Γₙ p₂.1 p₁.2 p₂.2 := by rw [hs p₂.1, one_mul]
    · simp [hj]
  set S := stackedObsMatrix K * Γ₀ * (stackedObsMatrix K)ᵀ + blockDiagNoiseCov Γₙ
  have hS_conj : (D * stackedObsMatrix K) * Γ₀ * (D * stackedObsMatrix K)ᵀ +
      blockDiagNoiseCov Γₙ = D * S * D := by
    rw [Matrix.transpose_mul, hDT, ← hB]; dsimp only [S]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hinv_conj : (D * S * D)⁻¹ = D * S⁻¹ * D := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hD_inv, Matrix.mul_assoc]
  rw [hstack, bayesLinearPostCov_def, bayesLinearPostCov_def, hS_conj, hinv_conj,
    Matrix.transpose_mul, hDT]; congr 1
  calc Γ₀ * ((stackedObsMatrix K)ᵀ * D) * (D * S⁻¹ * D) * (D * stackedObsMatrix K) * Γ₀
      = Γ₀ * (stackedObsMatrix K)ᵀ * (D * D) * S⁻¹ * (D * D) * stackedObsMatrix K * Γ₀ := by
        simp only [Matrix.mul_assoc]
    _ = Γ₀ * (stackedObsMatrix K)ᵀ * S⁻¹ * stackedObsMatrix K * Γ₀ := by
        rw [hDD, Matrix.mul_one, Matrix.mul_one]

/-- Signal-to-noise ratio scaling invariance: for `c ≠ 0`,
`bayesLinearPostCov Γ₀ (c • K) ((c ^ 2) • Γₙ) = bayesLinearPostCov Γ₀ K Γₙ`. -/
theorem bayesLinearPostCov_smul_sq (Γ₀ : Matrix nx nx ℝ) (K : Matrix ny nx ℝ)
    (Γₙ : Matrix ny ny ℝ) {c : ℝ} (hc : c ≠ 0) :
    bayesLinearPostCov Γ₀ (c • K) ((c ^ 2) • Γₙ) = bayesLinearPostCov Γ₀ K Γₙ := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc; set S : Matrix ny ny ℝ := K * Γ₀ * Kᵀ + Γₙ
  have hS_scale : (c • K) * Γ₀ * (c • K)ᵀ + (c ^ 2) • Γₙ = (c ^ 2) • S := by
    dsimp only [S]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, smul_add]
  have hinv_scale : ((c ^ 2) • S)⁻¹ = (c ^ 2)⁻¹ • S⁻¹ := by
    have hD : ((c ^ 2) • (1 : Matrix ny ny ℝ))⁻¹ = (c ^ 2)⁻¹ • (1 : Matrix ny ny ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hc2, one_smul]
    rw [show (c ^ 2) • S = ((c ^ 2) • (1 : Matrix ny ny ℝ)) * S by simp, Matrix.mul_inv_rev, hD,
      Matrix.mul_smul, Matrix.mul_one]
  rw [bayesLinearPostCov_def, bayesLinearPostCov_def, hS_scale, hinv_scale, Matrix.transpose_smul]
  congr 1; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [show c * ((c ^ 2)⁻¹ * c) = 1 by field_simp [hc], one_smul]
end Invariances
end SmoothnessAndInvariances

/-! ### 6. Coupled `Fin 2` Non-Vacuity Witnesses and Hypothesis-Sharpness Counterexamples -/

section FinTwoWitnesses
private def coupledPriorFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private def coupledNoiseFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else -1

private lemma posDef_coupled_helper {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian)
    (hq : ∀ x : Fin 2 → ℝ, 0 < x 0 ^ 2 + x 1 ^ 2 → 0 < star x ⬝ᵥ (M *ᵥ x)) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hM fun x hx ↦ hq x ?_
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> simp [h0, h1])
    have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1; positivity
  · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0; positivity

private lemma posDef_coupledPriorFinTwo : coupledPriorFinTwo.PosDef := by
  refine posDef_coupled_helper
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [coupledPriorFinTwo]) fun x hx ↦ ?_
  have hq : star x ⬝ᵥ (coupledPriorFinTwo *ᵥ x) = (x 0 + x 1) ^ 2 + (x 0 ^ 2 + x 1 ^ 2) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, coupledPriorFinTwo,
      Matrix.of_apply]; norm_num; ring
  rw [hq]; linarith [sq_nonneg (x 0 + x 1)]

private lemma posDef_coupledNoiseFinTwo : coupledNoiseFinTwo.PosDef := by
  refine posDef_coupled_helper
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [coupledNoiseFinTwo]) fun x hx ↦ ?_
  have hq : star x ⬝ᵥ (coupledNoiseFinTwo *ᵥ x) = (x 0 - x 1) ^ 2 + (x 0 ^ 2 + x 1 ^ 2) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, coupledNoiseFinTwo,
      Matrix.of_apply]; norm_num; ring
  rw [hq]; linarith [sq_nonneg (x 0 - x 1)]

private lemma inv_smul_one_fin_two {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- **Non-vacuity witness on `Fin 2`**: coupled non-diagonal positive-definite `Γ₀, Γₙ`
(`Γ₀ 0 1 ≠ 0`, `Γₙ 0 1 ≠ 0`) and `K = 1` jointly satisfy `(bayesLinearPostCov Γ₀ K Γₙ).PosDef`,
strict $A$-optimality variance reduction, and strictly positive expected information gain. -/
theorem exists_coupled_fin_two_bayesLinear_strict_infoGain :
    ∃ Γ₀ K Γₙ : Matrix (Fin 2) (Fin 2) ℝ,
      Γ₀.PosDef ∧ Γ₀ 0 1 ≠ 0 ∧ Γₙ.PosDef ∧ Γₙ 0 1 ≠ 0 ∧
      (bayesLinearPostCov Γ₀ K Γₙ).PosDef ∧
      0 < bayesAOptCriterion (1 : Matrix (Fin 2) (Fin 2) ℝ) (bayesLinearPostCov Γ₀ K Γₙ) ∧
      bayesAOptCriterion (1 : Matrix (Fin 2) (Fin 2) ℝ) (bayesLinearPostCov Γ₀ K Γₙ) <
        bayesAOptCriterion (1 : Matrix (Fin 2) (Fin 2) ℝ) Γ₀ ∧
      0 < bayesExpectedInfoGain Γ₀ (bayesLinearPostCov Γ₀ K Γₙ) := by
  have hS : coupledPriorFinTwo + coupledNoiseFinTwo = (4 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coupledPriorFinTwo, coupledNoiseFinTwo] <;>
      norm_num
  have hpost : bayesLinearPostCov coupledPriorFinTwo 1 coupledNoiseFinTwo = (3 / 4 : ℝ) • 1 := by
    rw [bayesLinearPostCov_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, hS, inv_smul_one_fin_two (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, coupledPriorFinTwo] <;> norm_num
  refine ⟨coupledPriorFinTwo, 1, coupledNoiseFinTwo, posDef_coupledPriorFinTwo,
    by simp [coupledPriorFinTwo], posDef_coupledNoiseFinTwo, by simp [coupledNoiseFinTwo],
    posDef_bayesLinearPostCov 1 posDef_coupledPriorFinTwo posDef_coupledNoiseFinTwo, ?_, ?_, ?_⟩
  · rw [bayesAOptCriterion_one_left, hpost]; simp
  · rw [bayesAOptCriterion_one_left, bayesAOptCriterion_one_left, hpost]
    simp [Matrix.trace, coupledPriorFinTwo]; norm_num
  · have hdet₀ : coupledPriorFinTwo.det = 3 := by
      rw [Matrix.det_fin_two]; simp [coupledPriorFinTwo]; norm_num
    have hdet_p : (bayesLinearPostCov coupledPriorFinTwo 1 coupledNoiseFinTwo).det = 9 / 16 := by
      rw [hpost, Matrix.det_fin_two]; simp; norm_num
    have hlt_log : Real.log (9 / 16 : ℝ) < Real.log 3 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [bayesExpectedInfoGain_def, bayesDOptCriterion_def, hdet₀, hdet_p]; linarith

/-- **Hypothesis-sharpness witness (`c ≠ 0`)**: at `c = 0` on `Fin 2`, SNR scaling invariance fails
for `Γ₀ = K = Γₙ = 1`. -/
theorem exists_fin_two_snr_scaling_zero_counterexample :
    ∃ Γ₀ K Γₙ : Matrix (Fin 2) (Fin 2) ℝ, Γ₀.PosDef ∧ Γₙ.PosDef ∧
      bayesLinearPostCov Γ₀ ((0 : ℝ) • K) (((0 : ℝ) ^ 2) • Γₙ) ≠ bayesLinearPostCov Γ₀ K Γₙ := by
  refine ⟨1, 1, 1, Matrix.PosDef.one, Matrix.PosDef.one, fun h ↦ ?_⟩
  have h00 := congr_fun (congr_fun h 0) 0
  have h11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 = (2 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  simp only [zero_smul, bayesLinearPostCov_def, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one, h11, inv_smul_one_fin_two (by norm_num : (2 : ℝ) ≠ 0)] at h00
  simp at h00; norm_num at h00

/-- **Hypothesis-sharpness witness (`Γ₀.PosSemidef` / `Γ₀.PosDef`)**: for `Γ₀ = (-3 / 2) • 1` on
`Fin 2` and `K = Γₙ = 1`, Loewner reduction fails and `bayesExpectedInfoGain Γ₀ Γpost < 0`. -/
theorem exists_fin_two_not_posSemidef_sub_of_not_posSemidef :
    ∃ Γ₀ K Γₙ : Matrix (Fin 2) (Fin 2) ℝ,
      Γ₀.IsSymm ∧ IsUnit Γ₀ ∧ ¬ Γ₀.PosSemidef ∧ Γₙ.PosDef ∧
      ¬ (Γ₀ - bayesLinearPostCov Γ₀ K Γₙ).PosSemidef ∧
      bayesExpectedInfoGain Γ₀ (bayesLinearPostCov Γ₀ K Γₙ) < 0 := by
  set Γ₀ : Matrix (Fin 2) (Fin 2) ℝ := (-3 / 2 : ℝ) • 1
  have hsymm : Γ₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Γ₀]
  have hdet₀ : Γ₀.det = 9 / 4 := by rw [Matrix.det_fin_two]; simp [Γ₀]; norm_num
  have hunit := (Matrix.isUnit_iff_isUnit_det Γ₀).mpr (isUnit_iff_ne_zero.mpr (by linarith))
  have hnpsd : ¬ Γ₀.PosSemidef := fun h ↦ by
    have htr := h.trace_nonneg; simp [Γ₀, Matrix.trace_smul, Matrix.trace_one] at htr; linarith
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ) * Γ₀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ + 1 =
      (-(2⁻¹ : ℝ)) • 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Γ₀] <;> norm_num
  have hpost : bayesLinearPostCov Γ₀ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = (3 : ℝ) • 1 := by
    rw [bayesLinearPostCov_def, hS, inv_smul_one_fin_two (by norm_num : -(2⁻¹ : ℝ) ≠ 0)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Γ₀] <;> norm_num
  refine ⟨Γ₀, 1, 1, hsymm, hunit, hnpsd, Matrix.PosDef.one, fun hpsd ↦ ?_, ?_⟩
  · have htr := hpsd.trace_nonneg
    rw [hpost] at htr; simp [Γ₀, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one] at htr
    linarith
  · have hdet_p : (bayesLinearPostCov Γ₀ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).det = 9 := by
      rw [hpost, Matrix.det_fin_two]; simp; norm_num
    have hlt_log := Real.log_lt_log (by norm_num : (0 : ℝ) < 9 / 4) (by norm_num : (9 / 4 : ℝ) < 9)
    rw [bayesExpectedInfoGain_def, bayesDOptCriterion_def, hdet₀, hdet_p]; linarith

/-- **Hypothesis-sharpness witness (`∀ j, (Γₙ j).PosDef` in `inv_blockDiagNoiseCov`)**: when stage
`0` has noise covariance `1` and stage `1` has singular covariance `0` on `Fin 2`, blockwise
inversion of `blockDiagNoiseCov` fails under totalized matrix inversion. -/
theorem exists_fin_two_inv_blockDiagNoiseCov_singular_ne :
    ∃ Γₙ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (Γₙ 0).PosDef ∧ (Γₙ 1).PosSemidef ∧ ¬ (Γₙ 1).PosDef ∧
      (blockDiagNoiseCov Γₙ)⁻¹ ≠ blockDiagNoiseCov (fun j ↦ (Γₙ j)⁻¹) := by
  let Γₙ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, 0]
  refine ⟨Γₙ, Matrix.PosDef.one, Matrix.PosSemidef.zero,
    fun h ↦ by have hp := h.det_pos; simp [Γₙ] at hp, fun heq ↦ ?_⟩
  have hdet0 : (blockDiagNoiseCov Γₙ).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero ((1 : Fin 2), (0 : Fin 2))
    rintro ⟨j, i⟩; fin_cases j <;> simp [blockDiagNoiseCov_apply, Γₙ]
  have hinv0 : (blockDiagNoiseCov Γₙ)⁻¹ = 0 := by
    rw [Matrix.inv_def, hdet0, Ring.inverse_zero, zero_smul]
  have hentry := congr_fun (congr_fun heq (0, 0)) (0, 0)
  rw [hinv0] at hentry; simp [blockDiagNoiseCov_apply, Γₙ] at hentry
end FinTwoWitnesses
end ProbabilityTheory
