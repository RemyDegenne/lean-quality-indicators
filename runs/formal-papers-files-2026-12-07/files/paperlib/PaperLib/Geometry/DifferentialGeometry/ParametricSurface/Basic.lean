module

public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Parametric Surfaces in Euclidean 3-Space

This module develops the foundational extrinsic differential geometry of parametrized surfaces
$\sigma : \mathbb{R}^2 \to \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 2) →`
`EuclideanSpace ℝ (Fin 3)`), bridging coordinate-matrix formulas directly to
`TauCeti.secondFundamentalForm`, `TauCeti.shapeOperator`, and `TauCeti.meanCurvatureVector`,
together with general matrix-curve inverse differentiation:

1. **Matrix inverse calculus (`hasDerivAt_matrix_inv`, `hasDerivAt_matrix_mul_inv_mulVec`)**:
   entrywise characterization of `HasDerivAt` under the `L∞` matrix operator norm, the
   derivative `(A⁻¹)' = -A⁻¹ A' A⁻¹` of nonsingular `n × n` matrix curves via determinant
   and adjugate regularity, and the three-term Leibniz rule for
   `t ↦ G t *ᵥ ((A t)⁻¹ *ᵥ v t)`.
2. **Coordinate tangents, cross-product normal, and first fundamental form**: coordinate tangents
   `ParametricSurface.paramTangent`, mixed partial derivatives
   `ParametricSurface.paramSecondDeriv`, cross-product normal `ParametricSurface.normalCross`,
   unit normal `ParametricSurface.unitNormal`, orthogonality to the tangent plane, and the Gram
   metric `ParametricSurface.firstFundForm` with `det I = ‖normalCross‖^2` and equivalence of
   `I.PosDef`, `Function.Injective (fderiv ℝ σ p)`, and `normalCross σ p ≠ 0`.
3. **Second fundamental form, Weingarten map, Gaussian curvature, and `TauCeti` bridges**:
   coordinate matrix `ParametricSurface.secondFundFormMat`, Weingarten matrix
   `ParametricSurface.weingartenMatrix`, Gaussian curvature `ParametricSurface.gaussCurvature`,
   the determinant ratio formula `K = det II / det I`, identification of
   `ParametricSurface.weingartenMatrix` with `-LinearMap.toMatrix b b (TauCeti.shapeOperator ...)`,
   and trace duality
   `-(weingartenMatrix σ p).trace = ⟪unitNormal σ p, meanCurvatureVector σ p⟫`.
4. **Canonical `ℝ² → ℝ³` witnesses**: an immersed hyperbolic saddle with positive-definite
   first fundamental form and `gaussCurvature = -4 < 0`, and a singular map with vanishing normal
   cross product and non-positive-definite first fundamental form.

## Main declarations

- `hasDerivAt_matrix_iff_entrywise`, `hasDerivAt_matrix_mulVec`, `hasDerivAt_matrix_inv`,
  `hasDerivAt_matrix_inv_of_entrywise`, `hasDerivAt_matrix_mul_inv_mulVec`.
- `ParametricSurface.paramTangent`, `ParametricSurface.paramSecondDeriv`,
  `ParametricSurface.normalCross`, `ParametricSurface.unitNormal`.
- `ParametricSurface.firstFundForm`, `ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross`,
  `ParametricSurface.norm_normalCross_eq_sqrt_det`, `ParametricSurface.firstFundForm_posDef_iff`.
- `ParametricSurface.secondFundFormMat`,
  `ParametricSurface.secondFundFormMat_apply_eq_inner_secondFundamentalForm`.
- `ParametricSurface.weingartenMatrix`, `ParametricSurface.gaussCurvature`,
  `ParametricSurface.gaussCurvature_eq_det_div`,
  `ParametricSurface.weingartenMatrix_eq_neg_toMatrix_shapeOperator`,
  `ParametricSurface.gaussCurvature_eq_det_shapeOperator`,
  `ParametricSurface.neg_trace_weingartenMatrix_eq_inner_meanCurvatureVector`.
- `ParametricSurface.firstFundForm_posDef_saddle_zero`,
  `ParametricSurface.gaussCurvature_saddle_zero`,
  `ParametricSurface.not_firstFundForm_posDef_degenerate_zero`.
-/

@[expose] public section

open Function Matrix WithLp
open scoped ComplexOrder ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

/-! ### Matrix curve inverse differentiation and three-term Leibniz rule -/

section MatrixCalculus

open scoped Matrix.Norms.Operator

private def entryCLM {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm M i j

private def ofCLM {m n : ℕ} : (Fin m → Fin n → ℝ) →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    n
    fun f ↦ by
      have hsup : ((Finset.univ : Finset (Fin m)).sup fun i ↦ ∑ j : Fin n, ‖f i j‖₊) ≤
          (n : NNReal) * ‖f‖₊ := by
        refine Finset.sup_le fun i _ ↦ ?_
        calc
          ∑ j : Fin n, ‖f i j‖₊ ≤ ∑ _j : Fin n, ‖f‖₊ :=
            Finset.sum_le_sum fun j _ ↦
              (nnNorm_le_pi_nnNorm (f i) j).trans (nnNorm_le_pi_nnNorm f i)
          _ = (n : NNReal) * ‖f‖₊ := by simp
      change ‖Matrix.of f‖ ≤ (n : ℝ) * ‖f‖
      rw [Matrix.linfty_opNorm_def]
      exact_mod_cast hsup

private def mulVecBL (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.mkContinuous₂
    { toFun := fun M ↦
        { toFun := fun x ↦ M *ᵥ x
          map_add' := fun x y ↦ Matrix.mulVec_add M x y
          map_smul' := fun c x ↦ by simp [Matrix.mulVec_smul] }
      map_add' := fun M N ↦ by ext x i; simp [Matrix.add_mulVec]
      map_smul' := fun c M ↦ by ext x i; simp [Matrix.smul_mulVec] }
    1
    fun M x ↦ by
      change ‖M *ᵥ x‖ ≤ 1 * ‖M‖ * ‖x‖
      simpa only [one_mul] using Matrix.linfty_opNorm_mulVec M x

/-- A matrix-valued curve is differentiable at `s` with derivative `A'` (under the `L∞` matrix
operator norm) if and only if each entry curve `t ↦ A t i j` has derivative `A' i j` at `s`. -/
theorem hasDerivAt_matrix_iff_entrywise {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {A' : Matrix (Fin m) (Fin n) ℝ} {s : ℝ} :
    HasDerivAt A A' s ↔ ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) s := by
  refine ⟨fun hA i j ↦ (entryCLM i j).hasFDerivAt.comp_hasDerivAt s hA, fun h_entry ↦ ?_⟩
  have hpi : HasDerivAt (fun t i j ↦ A t i j) (fun i j ↦ A' i j) s :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h_entry i j
  exact ofCLM.hasFDerivAt.comp_hasDerivAt s hpi

/-- Product rule for multiplying a matrix-valued curve and a vector-valued curve. -/
theorem hasDerivAt_matrix_mulVec {m n : ℕ} {M : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {M' : Matrix (Fin m) (Fin n) ℝ} {x : ℝ → Fin n → ℝ} {x' : Fin n → ℝ} {s : ℝ}
    (hM : HasDerivAt M M' s) (hx : HasDerivAt x x' s) :
    HasDerivAt (fun t ↦ M t *ᵥ x t) (M' *ᵥ x s + M s *ᵥ x') s := by
  simpa [mulVecBL, add_comm] using
    (mulVecBL m n).hasDerivAt_of_bilinear (fun _ ↦ hM) (fun _ ↦ hx)

/-- **Derivative of the matrix inverse.** If a square matrix curve
`A : ℝ → Matrix (Fin n) (Fin n) ℝ` is differentiable at `s` with derivative `A'` and
`IsUnit (A s).det`, then `t ↦ (A t)⁻¹` is differentiable at `s` with derivative
`-(A s)⁻¹ * A' * (A s)⁻¹`. -/
theorem hasDerivAt_matrix_inv {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A' : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hA : HasDerivAt A A' s) (hdet : IsUnit (A s).det) :
    HasDerivAt (fun t ↦ (A t)⁻¹) (-(A s)⁻¹ * A' * (A s)⁻¹) s := by
  have hdet_ne : (A s).det ≠ 0 := hdet.ne_zero
  have hdet_diff : DifferentiableAt ℝ (fun t ↦ (A t).det) s :=
    (Matrix.differentiable_det (A s)).comp s hA.differentiableAt
  have hinv_det : DifferentiableAt ℝ (fun t ↦ ((A t).det)⁻¹) s := hdet_diff.inv hdet_ne
  have hA_entry : ∀ i j, DifferentiableAt ℝ (fun t ↦ A t i j) s :=
    fun i j ↦ ((hasDerivAt_matrix_iff_entrywise.mp hA) i j).differentiableAt
  have hadj_diff : DifferentiableAt ℝ (fun t ↦ (A t).adjugate) s :=
    (hasDerivAt_matrix_iff_entrywise.mpr fun i j ↦
      (Matrix.differentiableAt_adjugate_apply A s hA_entry i j).hasDerivAt).differentiableAt
  have hinv_eq :
      (fun t ↦ (A t)⁻¹) = (fun t ↦ ((A t).det)⁻¹) • fun t ↦ (A t).adjugate := by
    funext t
    change (A t)⁻¹ = (A t).det⁻¹ • (A t).adjugate
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  have hinv_deriv : HasDerivAt (fun t ↦ (A t)⁻¹) (deriv (fun t ↦ (A t)⁻¹) s) s :=
    (hinv_eq ▸ hinv_det.smul hadj_diff).hasDerivAt
  have hmul : HasDerivAt (fun t ↦ A t * (A t)⁻¹)
      (A' * (A s)⁻¹ + A s * deriv (fun t ↦ (A t)⁻¹) s) s := hA.mul hinv_deriv
  have hev :
      (fun t ↦ A t * (A t)⁻¹) =ᶠ[𝓝 s] fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    filter_upwards [hdet_diff.continuousAt.eventually_ne hdet_ne] with t ht
    exact Matrix.mul_nonsing_inv (A t) ht.isUnit
  have hsum : A' * (A s)⁻¹ + A s * deriv (fun t ↦ (A t)⁻¹) s = 0 :=
    hmul.unique ((hasDerivAt_const s (1 : Matrix (Fin n) (Fin n) ℝ)).congr_of_eventuallyEq hev)
  have hsolve : deriv (fun t ↦ (A t)⁻¹) s = -(A s)⁻¹ * A' * (A s)⁻¹ := by
    have hmul_left : (A s)⁻¹ * (A' * (A s)⁻¹ + A s * deriv (fun t ↦ (A t)⁻¹) s) = 0 := by
      rw [hsum, Matrix.mul_zero]
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul_cancel_left _ _ hdet] at hmul_left
    simpa only [Matrix.neg_mul, Matrix.mul_assoc] using eq_neg_of_add_eq_zero_right hmul_left
  exact hsolve ▸ hinv_deriv

/-- Entrywise variant of `hasDerivAt_matrix_inv`: if all entries of `A` are differentiable at `s`
with derivative entries `A' i j` and `(A s).det ≠ 0`, then `t ↦ (A t)⁻¹` has derivative
`-(A s)⁻¹ * A' * (A s)⁻¹` at `s`. -/
theorem hasDerivAt_matrix_inv_of_entrywise {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A' : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) s) (hdet : (A s).det ≠ 0) :
    HasDerivAt (fun t ↦ (A t)⁻¹) (-(A s)⁻¹ * A' * (A s)⁻¹) s :=
  hasDerivAt_matrix_inv (hasDerivAt_matrix_iff_entrywise.mpr hA) hdet.isUnit

/-- **Three-term Leibniz conversion.** Differentiating `t ↦ G t *ᵥ ((A t)⁻¹ *ᵥ v t)` at `s`
when `A s` has unit determinant produces the three Leibniz terms from `G'`,
`(A⁻¹)' = -A⁻¹ A' A⁻¹`, and `v'`. -/
theorem hasDerivAt_matrix_mul_inv_mulVec {m n : ℕ}
    {G : ℝ → Matrix (Fin m) (Fin n) ℝ} {G' : Matrix (Fin m) (Fin n) ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {A' : Matrix (Fin n) (Fin n) ℝ}
    {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ} {s : ℝ}
    (hG : HasDerivAt G G' s) (hA : HasDerivAt A A' s) (hdet : IsUnit (A s).det)
    (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t ↦ G t *ᵥ ((A t)⁻¹ *ᵥ v t))
      (G' *ᵥ ((A s)⁻¹ *ᵥ v s) +
        G s *ᵥ ((-(A s)⁻¹ * A' * (A s)⁻¹) *ᵥ v s) +
        G s *ᵥ ((A s)⁻¹ *ᵥ v')) s := by
  have hinv := hasDerivAt_matrix_inv hA hdet
  have hiv := hasDerivAt_matrix_mulVec hinv hv
  simpa only [Matrix.mulVec_add, add_assoc] using hasDerivAt_matrix_mulVec hG hiv

end MatrixCalculus

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Coordinate tangents, normal cross product, and unit normal -/

section CoreDefs

/-- The `i`-th coordinate tangent vector `∂σ/∂uⁱ(p)` of a surface parametrization
`σ : ℝ² → ℝ³` at `p`. -/
def paramTangent (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) : ℝ³ :=
  fderiv ℝ σ p (EuclideanSpace.single i 1)

/-- Defining formula for `ParametricSurface.paramTangent`. -/
theorem paramTangent_def (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) :
    paramTangent σ p i = fderiv ℝ σ p (EuclideanSpace.single i 1) := rfl

/-- The second coordinate partial derivative `∂²σ/(∂uⁱ ∂uʲ)(p)` of a surface
parametrization `σ : ℝ² → ℝ³` at `p`. -/
def paramSecondDeriv (σ : ℝ² → ℝ³) (p : ℝ²) (i j : Fin 2) : ℝ³ :=
  fderiv ℝ (fun q ↦ paramTangent σ q j) p (EuclideanSpace.single i 1)

/-- Defining formula for `ParametricSurface.paramSecondDeriv`. -/
theorem paramSecondDeriv_def (σ : ℝ² → ℝ³) (p : ℝ²) (i j : Fin 2) :
    paramSecondDeriv σ p i j =
      fderiv ℝ (fun q ↦ paramTangent σ q j) p (EuclideanSpace.single i 1) := rfl

/-- The unnormalized normal vector `∂σ/∂u⁰ × ∂σ/∂u¹` of a surface parametrization `σ`
at `p`. -/
def normalCross (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ³ :=
  toLp 2 (ofLp (paramTangent σ p 0) ⨯₃ ofLp (paramTangent σ p 1))

/-- Defining formula for `ParametricSurface.normalCross`. -/
theorem normalCross_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    normalCross σ p = toLp 2 (ofLp (paramTangent σ p 0) ⨯₃ ofLp (paramTangent σ p 1)) := rfl

/-- The unit normal vector `N = ‖∂₀σ × ∂₁σ‖⁻¹ (∂₀σ × ∂₁σ)` of `σ` at `p`. When
`normalCross σ p = 0`, it defaults to `0`. -/
def unitNormal (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ³ :=
  ‖normalCross σ p‖⁻¹ • normalCross σ p

/-- Defining formula for `ParametricSurface.unitNormal`. -/
theorem unitNormal_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    unitNormal σ p = ‖normalCross σ p‖⁻¹ • normalCross σ p := rfl

/-- When `normalCross σ p = 0`, `ParametricSurface.unitNormal σ p` vanishes by convention. -/
@[simp]
theorem unitNormal_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p = 0) :
    unitNormal σ p = 0 := by
  simp [unitNormal_def, h]

/-- Expanding the differential `fderiv ℝ σ p v` in the coordinate tangent vectors. -/
theorem fderiv_eq_sum_paramTangent (σ : ℝ² → ℝ³) (p v : ℝ²) :
    fderiv ℝ σ p v = ∑ i : Fin 2, v i • paramTangent σ p i := by
  have hv : ∑ i : Fin 2, v i • EuclideanSpace.single i (1 : ℝ) = v := by
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  calc
    fderiv ℝ σ p v
      = fderiv ℝ σ p (∑ i : Fin 2, v i • EuclideanSpace.single i 1) := by rw [hv]
    _ = ∑ i : Fin 2, v i • paramTangent σ p i := by simp [map_smul, paramTangent_def]

/-- Two-component expansion of `fderiv ℝ σ p v` in `paramTangent σ p 0` and
`paramTangent σ p 1`. -/
theorem fderiv_apply_fin_two (σ : ℝ² → ℝ³) (p v : ℝ²) :
    fderiv ℝ σ p v = v 0 • paramTangent σ p 0 + v 1 • paramTangent σ p 1 := by
  rw [fderiv_eq_sum_paramTangent, Fin.sum_univ_two]

/-- Characterization of `(fderiv ℝ σ p).range` as combinations of `paramTangent σ p 0` and
`paramTangent σ p 1`. -/
theorem mem_range_fderiv_iff (σ : ℝ² → ℝ³) (p : ℝ²) (w : ℝ³) :
    w ∈ (fderiv ℝ σ p).range ↔
      ∃ c₀ c₁ : ℝ, w = c₀ • paramTangent σ p 0 + c₁ • paramTangent σ p 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v 0, v 1, by rw [ContinuousLinearMap.coe_coe, fderiv_apply_fin_two]⟩
  · rintro ⟨c₀, c₁, rfl⟩
    refine ⟨toLp 2 ![c₀, c₁], ?_⟩
    rw [ContinuousLinearMap.coe_coe, fderiv_apply_fin_two]
    simp

/-- At a `C²` point, `paramSecondDeriv σ p i j` agrees with the second Fréchet derivative
`fderiv ℝ (fderiv ℝ σ) p` evaluated on the coordinate basis vectors. -/
theorem paramSecondDeriv_eq_fderiv_fderiv {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (i j : Fin 2) :
    paramSecondDeriv σ p i j =
      fderiv ℝ (fderiv ℝ σ) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [paramSecondDeriv_def]
  have hd : HasFDerivAt (fun q ↦ paramTangent σ q j)
      ((fderiv ℝ (fderiv ℝ σ) p).flip (EuclideanSpace.single j 1)) p := by
    simpa only [paramTangent_def] using
      hσ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  rw [hd.fderiv]
  rfl

/-- **Schwarz symmetry.** At a `C²` point of `σ`, the mixed partial derivatives
`paramSecondDeriv σ p i j` commute in `i` and `j`. -/
theorem paramSecondDeriv_comm {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (i j : Fin 2) :
    paramSecondDeriv σ p i j = paramSecondDeriv σ p j i := by
  rw [paramSecondDeriv_eq_fderiv_fderiv hσ i j, paramSecondDeriv_eq_fderiv_fderiv hσ j i]
  exact (hσ.isSymmSndFDerivAt (by simp)).eq _ _

/-- Each coordinate tangent vector is orthogonal to `normalCross σ p`. -/
@[simp]
theorem inner_paramTangent_normalCross_zero (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) :
    inner ℝ (paramTangent σ p i) (normalCross σ p) = 0 := by
  fin_cases i
  · simp [normalCross_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
      dot_self_cross]
  · simp [normalCross_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
      dot_cross_self]

/-- `normalCross σ p` is orthogonal to each coordinate tangent vector. -/
@[simp]
theorem inner_normalCross_paramTangent_zero (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) :
    inner ℝ (normalCross σ p) (paramTangent σ p i) = 0 := by
  rw [real_inner_comm, inner_paramTangent_normalCross_zero]

/-- Each coordinate tangent vector is orthogonal to `unitNormal σ p`. -/
@[simp]
theorem inner_paramTangent_unitNormal (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) :
    inner ℝ (paramTangent σ p i) (unitNormal σ p) = 0 := by
  simp [unitNormal_def, inner_smul_right]

/-- `unitNormal σ p` is orthogonal to each coordinate tangent vector. -/
@[simp]
theorem inner_unitNormal_paramTangent (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) :
    inner ℝ (unitNormal σ p) (paramTangent σ p i) = 0 := by
  rw [real_inner_comm, inner_paramTangent_unitNormal]

/-- When `normalCross σ p ≠ 0`, `unitNormal σ p` has Euclidean norm `1`. -/
theorem norm_unitNormal_of_ne_zero {σ : ℝ² → ℝ³} {p : ℝ²} (h : normalCross σ p ≠ 0) :
    ‖unitNormal σ p‖ = 1 := by
  rw [unitNormal_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- When `normalCross σ p ≠ 0`, `inner ℝ (unitNormal σ p) (unitNormal σ p) = 1`. -/
theorem inner_self_unitNormal_of_ne_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p ≠ 0) :
    inner ℝ (unitNormal σ p) (unitNormal σ p) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitNormal_of_ne_zero h, one_pow]

/-- `normalCross σ p` belongs to the normal space `(fderiv ℝ σ p).rangeᗮ`. -/
theorem normalCross_mem_orthogonal_range_fderiv (σ : ℝ² → ℝ³) (p : ℝ²) :
    normalCross σ p ∈ (fderiv ℝ σ p).rangeᗮ := by
  rw [Submodule.mem_orthogonal']
  rintro _ ⟨v, rfl⟩
  rw [ContinuousLinearMap.coe_coe, fderiv_apply_fin_two, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, inner_normalCross_paramTangent_zero,
    inner_normalCross_paramTangent_zero]
  simp

/-- `unitNormal σ p` belongs to the normal space `(fderiv ℝ σ p).rangeᗮ`. -/
@[simp]
theorem unitNormal_mem_orthogonal_range_fderiv (σ : ℝ² → ℝ³) (p : ℝ²) :
    unitNormal σ p ∈ (fderiv ℝ σ p).rangeᗮ := by
  rw [unitNormal_def]
  exact Submodule.smul_mem _ _ (normalCross_mem_orthogonal_range_fderiv σ p)

end CoreDefs

/-! ### First fundamental form, regularity, and positive definiteness -/

section FirstFundamentalForm

/-- The **first fundamental form** `I(p) = (⟨∂ᵢσ(p), ∂ⱼσ(p)⟩)_{i,j}` of a parametrized
surface `σ : ℝ² → ℝ³` at `p`. -/
def firstFundForm (σ : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (paramTangent σ p i) (paramTangent σ p j)

/-- Defining formula for `ParametricSurface.firstFundForm`. -/
theorem firstFundForm_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    firstFundForm σ p =
      Matrix.of fun i j ↦ inner ℝ (paramTangent σ p i) (paramTangent σ p j) := rfl

/-- Entrywise evaluation of `ParametricSurface.firstFundForm`. -/
@[simp]
theorem firstFundForm_apply (σ : ℝ² → ℝ³) (p : ℝ²) (i j : Fin 2) :
    firstFundForm σ p i j = inner ℝ (paramTangent σ p i) (paramTangent σ p j) := rfl

/-- `firstFundForm σ p` coincides with the Gram matrix of the coordinate tangent vectors. -/
theorem firstFundForm_eq_gram (σ : ℝ² → ℝ³) (p : ℝ²) :
    firstFundForm σ p = Matrix.gram ℝ (paramTangent σ p) := rfl

/-- `firstFundForm σ p` is a symmetric `2 × 2` real matrix. -/
theorem firstFundForm_isSymm (σ : ℝ² → ℝ³) (p : ℝ²) : (firstFundForm σ p).IsSymm := by
  ext i j; simp [real_inner_comm]

/-- `firstFundForm σ p` is Hermitian (self-adjoint). -/
theorem firstFundForm_isHermitian (σ : ℝ² → ℝ³) (p : ℝ²) :
    (firstFundForm σ p).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (firstFundForm_isSymm σ p)

/-- `firstFundForm σ p` is always positive semidefinite. -/
theorem firstFundForm_posSemidef (σ : ℝ² → ℝ³) (p : ℝ²) :
    (firstFundForm σ p).PosSemidef :=
  Matrix.posSemidef_gram ℝ (paramTangent σ p)

/-- The induced metric quadratic pairing `⟨Dσ(p) v, Dσ(p) w⟩` is represented by
`firstFundForm σ p` in coordinates. -/
theorem inner_fderiv_eq_dotProduct_firstFundForm_mulVec (σ : ℝ² → ℝ³) (p v w : ℝ²) :
    inner ℝ (fderiv ℝ σ p v) (fderiv ℝ σ p w) =
      ofLp v ⬝ᵥ (firstFundForm σ p *ᵥ ofLp w) := by
  rw [fderiv_eq_sum_paramTangent, fderiv_eq_sum_paramTangent, firstFundForm_eq_gram,
    ← Matrix.star_dotProduct_gram_mulVec]
  simp

/-- **Area element identity.** The determinant of the first fundamental form equals the squared
Euclidean norm of `normalCross σ p`: `det I(p) = ‖∂₀σ × ∂₁σ‖²`. -/
theorem firstFundForm_det_eq_norm_sq_normalCross (σ : ℝ² → ℝ³) (p : ℝ²) :
    (firstFundForm σ p).det = ‖normalCross σ p‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, normalCross_def, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, cross_dot_cross, Matrix.det_fin_two]
  simp only [firstFundForm_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  ring

/-- The determinant of `firstFundForm σ p` is nonnegative. -/
theorem firstFundForm_det_nonneg (σ : ℝ² → ℝ³) (p : ℝ²) :
    0 ≤ (firstFundForm σ p).det := by
  rw [firstFundForm_det_eq_norm_sq_normalCross]; positivity

/-- The norm of `normalCross σ p` equals `√(det (firstFundForm σ p))`. -/
theorem norm_normalCross_eq_sqrt_det (σ : ℝ² → ℝ³) (p : ℝ²) :
    ‖normalCross σ p‖ = √((firstFundForm σ p).det) := by
  rw [firstFundForm_det_eq_norm_sq_normalCross, Real.sqrt_sq (norm_nonneg _)]

/-- Strict positivity of `det (firstFundForm σ p)` is equivalent to `normalCross σ p ≠ 0`. -/
theorem firstFundForm_det_pos_iff (σ : ℝ² → ℝ³) (p : ℝ²) :
    0 < (firstFundForm σ p).det ↔ normalCross σ p ≠ 0 := by
  rw [firstFundForm_det_eq_norm_sq_normalCross, sq_pos_iff, norm_ne_zero_iff]

/-- Invertibility of `firstFundForm σ p` is equivalent to `normalCross σ p ≠ 0`. -/
theorem isUnit_firstFundForm_det_iff (σ : ℝ² → ℝ³) (p : ℝ²) :
    IsUnit (firstFundForm σ p).det ↔ normalCross σ p ≠ 0 := by
  rw [isUnit_iff_ne_zero, ne_eq, firstFundForm_det_eq_norm_sq_normalCross, sq_eq_zero_iff,
    norm_eq_zero]

/-- Injectivity of `fderiv ℝ σ p` is equivalent to linear independence of `paramTangent σ p`. -/
theorem injective_fderiv_iff_linearIndependent_paramTangent (σ : ℝ² → ℝ³) (p : ℝ²) :
    Injective (fderiv ℝ σ p) ↔ LinearIndependent ℝ (paramTangent σ p) := by
  refine ⟨fun hinj ↦ ?_, fun hli ↦ ?_⟩
  · have hcomp : paramTangent σ p = (fderiv ℝ σ p : ℝ² →ₗ[ℝ] ℝ³) ∘
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
      funext i; simp [paramTangent_def, EuclideanSpace.basisFun_apply]
    rw [hcomp]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.map' _
      (LinearMap.ker_eq_bot.mpr hinj)
  · rw [injective_iff_map_eq_zero]
    intro v hv
    change (fderiv ℝ σ p) v = 0 at hv
    rw [fderiv_eq_sum_paramTangent] at hv
    have hcoeff := Fintype.linearIndependent_iff.mp hli (fun i ↦ v i) hv
    ext i; exact hcoeff i

/-- Nonvanishing of `normalCross σ p` is equivalent to linear independence of
`paramTangent σ p`. -/
theorem normalCross_ne_zero_iff_linearIndependent (σ : ℝ² → ℝ³) (p : ℝ²) :
    normalCross σ p ≠ 0 ↔ LinearIndependent ℝ (paramTangent σ p) := by
  rw [← (isUnit_firstFundForm_det_iff σ p), isUnit_iff_ne_zero,
    ← (firstFundForm_posSemidef σ p).posDef_iff_det_ne_zero,
    firstFundForm_eq_gram, Matrix.posDef_gram_iff_linearIndependent]

/-- Injectivity of `fderiv ℝ σ p` is equivalent to `normalCross σ p ≠ 0`. -/
theorem injective_fderiv_iff_normalCross_ne_zero (σ : ℝ² → ℝ³) (p : ℝ²) :
    Injective (fderiv ℝ σ p) ↔ normalCross σ p ≠ 0 :=
  (injective_fderiv_iff_linearIndependent_paramTangent σ p).trans
    (normalCross_ne_zero_iff_linearIndependent σ p).symm

/-- `firstFundForm σ p` is positive definite if and only if `normalCross σ p ≠ 0`. -/
theorem firstFundForm_posDef_iff_normalCross_ne_zero (σ : ℝ² → ℝ³) (p : ℝ²) :
    (firstFundForm σ p).PosDef ↔ normalCross σ p ≠ 0 := by
  rw [(firstFundForm_posSemidef σ p).posDef_iff_det_ne_zero,
    firstFundForm_det_eq_norm_sq_normalCross, ne_eq, sq_eq_zero_iff, norm_eq_zero]

/-- **Immersion criterion via the first fundamental form.** `firstFundForm σ p` is positive
definite if and only if the differential `fderiv ℝ σ p` is injective. -/
theorem firstFundForm_posDef_iff (σ : ℝ² → ℝ³) (p : ℝ²) :
    (firstFundForm σ p).PosDef ↔ Injective (fderiv ℝ σ p) :=
  (firstFundForm_posDef_iff_normalCross_ne_zero σ p).trans
    (injective_fderiv_iff_normalCross_ne_zero σ p).symm

/-- TFAE characterization of regularity at `p`: positive definiteness of `firstFundForm σ p`,
injectivity of `fderiv ℝ σ p`, and nonvanishing of `normalCross σ p`. -/
theorem firstFundForm_posDef_tfae (σ : ℝ² → ℝ³) (p : ℝ²) :
    List.TFAE [(firstFundForm σ p).PosDef, Injective (fderiv ℝ σ p),
      normalCross σ p ≠ 0] := by
  tfae_have 1 ↔ 2 := firstFundForm_posDef_iff σ p
  tfae_have 2 ↔ 3 := injective_fderiv_iff_normalCross_ne_zero σ p
  tfae_finish

/-- At a regular point (`normalCross σ p ≠ 0`), every normal vector
`ν ∈ (fderiv ℝ σ p).rangeᗮ` is a scalar multiple of `unitNormal σ p`:
`ν = ⟨unitNormal σ p, ν⟩ • unitNormal σ p`. -/
theorem eq_smul_unitNormal_of_mem_orthogonal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross σ p ≠ 0) {ν : ℝ³} (hν : ν ∈ (fderiv ℝ σ p).rangeᗮ) :
    ν = inner ℝ (unitNormal σ p) ν • unitNormal σ p := by
  let N := unitNormal σ p
  let d := ν - inner ℝ N ν • N
  have hd_mem : d ∈ (fderiv ℝ σ p).rangeᗮ :=
    Submodule.sub_mem _ hν (Submodule.smul_mem _ _ (unitNormal_mem_orthogonal_range_fderiv σ p))
  have hd_tang : ∀ i : Fin 2, inner ℝ (paramTangent σ p i) d = 0 := fun i ↦
    (Submodule.mem_orthogonal _ d).mp hd_mem _ ⟨EuclideanSpace.single i 1, rfl⟩
  have hNN : inner ℝ N N = 1 := inner_self_unitNormal_of_ne_zero hnc
  have hd_N : inner ℝ N d = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hNN, mul_one, sub_self]
  have hli : LinearIndependent ℝ ![paramTangent σ p 0, paramTangent σ p 1, N] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_eq :
        c 0 • paramTangent σ p 0 + c 1 • paramTangent σ p 1 + c 2 • N = 0 := by
      simpa [Fin.sum_univ_three] using hc
    have hc2 : c 2 = 0 := by
      have hcn := congrArg (inner ℝ N) hc_eq
      have hN0 : inner ℝ N (paramTangent σ p 0) = 0 := inner_unitNormal_paramTangent σ p 0
      have hN1 : inner ℝ N (paramTangent σ p 1) = 0 := inner_unitNormal_paramTangent σ p 1
      rw [inner_zero_right, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, hN0, hN1, hNN, mul_zero, mul_zero,
        mul_one, zero_add, zero_add] at hcn
      exact hcn
    have hc_tang : c 0 • paramTangent σ p 0 + c 1 • paramTangent σ p 1 = 0 := by
      simpa [hc2] using hc_eq
    have hc01 := Fintype.linearIndependent_iff.mp
      ((normalCross_ne_zero_iff_linearIndependent σ p).mp hnc) ![c 0, c 1] (by
        simpa [Fin.sum_univ_two] using hc_tang)
    intro i; fin_cases i <;> [exact hc01 0; exact hc01 1; exact hc2]
  have hspan :
      Submodule.span ℝ (Set.range ![paramTangent σ p 0, paramTangent σ p 1, N]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  have hd_triple : ∀ w : ℝ³, inner ℝ w d = 0 := by
    intro w
    have hw :
        w ∈ Submodule.span ℝ (Set.range ![paramTangent σ p 0, paramTangent σ p 1, N]) := by
      rw [hspan]; trivial
    induction hw using Submodule.span_induction with
    | mem _ hmem =>
        rcases hmem with ⟨i, rfl⟩
        fin_cases i <;> [exact hd_tang 0; exact hd_tang 1; exact hd_N]
    | zero => simp
    | add _ _ _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul _ _ _ hx => simp [real_inner_smul_left, hx]
  exact sub_eq_zero.mp (ext_inner_left ℝ fun w ↦ by rw [hd_triple w, inner_zero_right])

end FirstFundamentalForm

/-! ### Second fundamental form, Weingarten map, Gaussian curvature, and `TauCeti` bridges -/

section SecondFundamentalFormAndCurvature

/-- The coordinate **second fundamental form matrix**
`II(p) = (⟨∂²σ/(∂uⁱ ∂uʲ)(p), N(p)⟩)_{i,j}` of a parametrized surface `σ : ℝ² → ℝ³` at `p`. -/
def secondFundFormMat (σ : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (paramSecondDeriv σ p i j) (unitNormal σ p)

/-- Defining formula for `ParametricSurface.secondFundFormMat`. -/
theorem secondFundFormMat_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    secondFundFormMat σ p =
      Matrix.of fun i j ↦ inner ℝ (paramSecondDeriv σ p i j) (unitNormal σ p) := rfl

/-- Entrywise evaluation of `ParametricSurface.secondFundFormMat`. -/
@[simp]
theorem secondFundFormMat_apply (σ : ℝ² → ℝ³) (p : ℝ²) (i j : Fin 2) :
    secondFundFormMat σ p i j = inner ℝ (paramSecondDeriv σ p i j) (unitNormal σ p) := rfl

/-- At a `C²` point of `σ`, `secondFundFormMat σ p` is symmetric. -/
theorem secondFundFormMat_isSymm {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) :
    (secondFundFormMat σ p).IsSymm := by
  ext i j; simp [paramSecondDeriv_comm hσ]

/-- **TauCeti second fundamental form bridge.** At a `C²` point of `σ`, each entry of
`secondFundFormMat σ p` agrees with the normal pairing of `TauCeti.secondFundamentalForm ℝ σ p`
on the standard coordinate basis vectors. -/
theorem secondFundFormMat_apply_eq_inner_secondFundamentalForm {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (i j : Fin 2) :
    secondFundFormMat σ p i j =
      inner ℝ (unitNormal σ p)
        (TauCeti.secondFundamentalForm ℝ σ p
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  rw [TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal
    (unitNormal_mem_orthogonal_range_fderiv σ p),
    ← paramSecondDeriv_eq_fderiv_fderiv hσ i j, real_inner_comm]
  rfl

/-- The **Weingarten matrix** `W(p) = -I(p)⁻¹ II(p)` of a parametrized surface `σ` at `p`.
When `firstFundForm σ p` is singular, `(firstFundForm σ p)⁻¹ = 0` so `W(p) = 0`. -/
def weingartenMatrix (σ : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(firstFundForm σ p)⁻¹ * secondFundFormMat σ p

/-- Defining formula for `ParametricSurface.weingartenMatrix`. -/
theorem weingartenMatrix_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    weingartenMatrix σ p = -(firstFundForm σ p)⁻¹ * secondFundFormMat σ p := rfl

/-- When `normalCross σ p = 0`, `weingartenMatrix σ p` vanishes by convention. -/
theorem weingartenMatrix_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p = 0) : weingartenMatrix σ p = 0 := by
  have hnot : ¬ IsUnit (firstFundForm σ p).det := by
    rw [isUnit_firstFundForm_det_iff]; exact not_not.mpr h
  rw [weingartenMatrix_def, Matrix.nonsing_inv_apply_not_isUnit _ hnot, neg_zero, Matrix.zero_mul]

/-- The **Gaussian curvature** `K(p) = det (weingartenMatrix σ p)` of `σ` at `p`. -/
def gaussCurvature (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  (weingartenMatrix σ p).det

/-- Defining formula for `ParametricSurface.gaussCurvature`. -/
theorem gaussCurvature_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    gaussCurvature σ p = (weingartenMatrix σ p).det := rfl

/-- When `normalCross σ p = 0`, `gaussCurvature σ p` vanishes by convention. -/
theorem gaussCurvature_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p = 0) : gaussCurvature σ p = 0 := by
  simp [gaussCurvature_def, weingartenMatrix_of_normalCross_eq_zero h]

/-- **Determinant ratio formula for Gaussian curvature.** At a regular point
(`normalCross σ p ≠ 0`),
`gaussCurvature σ p = det (secondFundFormMat σ p) / det (firstFundForm σ p)`. -/
theorem gaussCurvature_eq_det_div {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross σ p ≠ 0) :
    gaussCurvature σ p = (secondFundFormMat σ p).det / (firstFundForm σ p).det := by
  have hdet : IsUnit (firstFundForm σ p).det := (isUnit_firstFundForm_det_iff σ p).mpr hnc
  have hinv_det : (firstFundForm σ p)⁻¹.det = (firstFundForm σ p).det⁻¹ :=
    eq_inv_of_mul_eq_one_left (Matrix.det_nonsing_inv_mul_det (firstFundForm σ p) hdet)
  rw [gaussCurvature_def, weingartenMatrix_def, Matrix.det_mul, Matrix.det_neg,
    Fintype.card_fin, neg_one_pow_two, one_mul, hinv_det, div_eq_inv_mul]

private theorem firstFundForm_mulVec_shapeOperator_apply {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hinj : Injective (fderiv ℝ σ p)) (v : ℝ²) (i : Fin 2) :
    (firstFundForm σ p *ᵥ ofLp (TauCeti.shapeOperator σ p (unitNormal σ p) v)) i =
      (secondFundFormMat σ p *ᵥ ofLp v) i := by
  let S := TauCeti.shapeOperator σ p (unitNormal σ p)
  have hLHS : (firstFundForm σ p *ᵥ ofLp (S v)) i =
      inner ℝ (fderiv ℝ σ p (S v)) (fderiv ℝ σ p (EuclideanSpace.single i 1)) := by
    calc
      (firstFundForm σ p *ᵥ ofLp (S v)) i
        = ∑ k : Fin 2, firstFundForm σ p i k * (S v) k := rfl
      _ = inner ℝ (paramTangent σ p i) (∑ k : Fin 2, (S v) k • paramTangent σ p k) := by
          simp [Fin.sum_univ_two, inner_add_right, real_inner_smul_right, mul_comm]
      _ = inner ℝ (fderiv ℝ σ p (S v)) (fderiv ℝ σ p (EuclideanSpace.single i 1)) := by
          rw [← fderiv_eq_sum_paramTangent, real_inner_comm]; rfl
  rw [hLHS, TauCeti.inner_fderiv_shapeOperator_apply hinj, hσ.secondFundamentalForm_apply_comm]
  calc
    inner ℝ (unitNormal σ p)
        (TauCeti.secondFundamentalForm ℝ σ p (EuclideanSpace.single i 1) v)
      = inner ℝ (unitNormal σ p)
          (TauCeti.secondFundamentalForm ℝ σ p (EuclideanSpace.single i 1)
            (∑ j : Fin 2, v j • EuclideanSpace.single j 1)) := by
          have hv : ∑ j : Fin 2, v j • EuclideanSpace.single j (1 : ℝ) = v := by
            simpa [EuclideanSpace.basisFun_apply] using
              (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
          rw [hv]
    _ = ∑ j : Fin 2, secondFundFormMat σ p i j * v j := by
          simp only [map_sum, map_smul, inner_sum, real_inner_smul_right,
            secondFundFormMat_apply_eq_inner_secondFundamentalForm hσ, mul_comm]
    _ = (secondFundFormMat σ p *ᵥ ofLp v) i := rfl

/-- **Weingarten–shape operator column equation.** At a `C²` regular point, multiplying the
`j`-th column of `LinearMap.toMatrix b b (TauCeti.shapeOperator σ p (unitNormal σ p))` on the
left by `firstFundForm σ p` yields the `j`-th column of `secondFundFormMat σ p`. -/
theorem firstFundForm_mulVec_toMatrix_shapeOperator_col {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hinj : Injective (fderiv ℝ σ p)) (j : Fin 2) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    firstFundForm σ p *ᵥ
        (LinearMap.toMatrix b b (TauCeti.shapeOperator σ p (unitNormal σ p))).col j =
      (secondFundFormMat σ p).col j := by
  intro b
  ext i
  have hcol :
      (LinearMap.toMatrix b b (TauCeti.shapeOperator σ p (unitNormal σ p))).col j =
        ofLp (TauCeti.shapeOperator σ p (unitNormal σ p) (EuclideanSpace.single j 1)) := by
    ext k; simp [Matrix.col_apply, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply]
  rw [hcol, firstFundForm_mulVec_shapeOperator_apply hσ hinj]
  simp [Matrix.col_apply, Matrix.mulVec, dotProduct, PiLp.single_apply, Finset.sum_ite_eq']

/-- **Weingarten–shape operator matrix identity.** At a `C²` regular point,
`firstFundForm σ p * LinearMap.toMatrix b b (TauCeti.shapeOperator σ p (unitNormal σ p))` equals
`secondFundFormMat σ p`. -/
theorem firstFundForm_mul_toMatrix_shapeOperator {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hinj : Injective (fderiv ℝ σ p)) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    firstFundForm σ p *
        LinearMap.toMatrix b b (TauCeti.shapeOperator σ p (unitNormal σ p)) =
      secondFundFormMat σ p := by
  intro b
  ext i j
  have h := congrFun (firstFundForm_mulVec_toMatrix_shapeOperator_col hσ hinj j) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using h

/-- **TauCeti shape operator bridge.** At any `C²` point of `σ`, `weingartenMatrix σ p` equals
`-LinearMap.toMatrix b b (TauCeti.shapeOperator σ p (unitNormal σ p))` for
`b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis`. -/
theorem weingartenMatrix_eq_neg_toMatrix_shapeOperator {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    weingartenMatrix σ p =
      -LinearMap.toMatrix b b (TauCeti.shapeOperator σ p (unitNormal σ p)) := by
  intro b
  by_cases hinj : Injective (fderiv ℝ σ p)
  · have hdet : IsUnit (firstFundForm σ p).det :=
      (isUnit_firstFundForm_det_iff σ p).mpr
        ((injective_fderiv_iff_normalCross_ne_zero σ p).mp hinj)
    have hmul := congrArg (fun M ↦ (firstFundForm σ p)⁻¹ * M)
      (firstFundForm_mul_toMatrix_shapeOperator hσ hinj)
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdet] at hmul
    rw [weingartenMatrix_def, Matrix.neg_mul, hmul]
  · have hnc : normalCross σ p = 0 := by
      by_contra h
      exact hinj ((injective_fderiv_iff_normalCross_ne_zero σ p).mpr h)
    rw [weingartenMatrix_of_normalCross_eq_zero hnc,
      TauCeti.shapeOperator_of_not_injective hinj, map_zero, neg_zero]

/-- **Gaussian curvature equals determinant of the shape operator.** At any `C²` point of `σ`,
`gaussCurvature σ p = LinearMap.det (TauCeti.shapeOperator σ p (unitNormal σ p))`. -/
theorem gaussCurvature_eq_det_shapeOperator {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    gaussCurvature σ p =
      LinearMap.det (TauCeti.shapeOperator σ p (unitNormal σ p) : ℝ² →ₗ[ℝ] ℝ²) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [gaussCurvature_def, weingartenMatrix_eq_neg_toMatrix_shapeOperator hσ, Matrix.det_neg,
    Fintype.card_fin, neg_one_pow_two, one_mul, LinearMap.det_toMatrix]

/-- **TauCeti mean curvature bridge.** At any `C²` point of `σ`, the negative trace of the
Weingarten matrix equals `⟪unitNormal σ p, TauCeti.meanCurvatureVector σ p⟫`. -/
theorem neg_trace_weingartenMatrix_eq_inner_meanCurvatureVector {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    -(weingartenMatrix σ p).trace =
      inner ℝ (unitNormal σ p) (TauCeti.meanCurvatureVector σ p) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [weingartenMatrix_eq_neg_toMatrix_shapeOperator hσ, Matrix.trace_neg, neg_neg,
    ← LinearMap.trace_eq_matrix_trace ℝ b, TauCeti.inner_meanCurvatureVector]

end SecondFundamentalFormAndCurvature

/-! ### Non-vacuity witnesses in `ℝ² → ℝ³` -/

section Witnesses

private lemma fderiv_saddle_surface (q : ℝ²) :
    fderiv ℝ (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) q =
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 3) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (1 : Fin 3) 1) +
        (((2 * q 0) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 -
            (2 * q 1) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (2 : Fin 3) 1)) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) =
      fun p ↦ P0 p • e0 + P1 p • e1 + (P0 p * P0 p - P1 p * P1 p) • e2 := by
    funext p; ext k; fin_cases k <;> simp [P0, P1, e0, e1, e2, sq]
  have h0 := P0.hasFDerivAt (x := q) |>.smul_const e0
  have h1 := P1.hasFDerivAt (x := q) |>.smul_const e1
  have hq0 : HasFDerivAt (fun p ↦ P0 p * P0 p) ((2 * q 0) • P0) q := by
    convert (P0.hasFDerivAt (x := q)).mul (P0.hasFDerivAt (x := q)) using 1
    ext v; simp [P0]; ring
  have hq1 : HasFDerivAt (fun p ↦ P1 p * P1 p) ((2 * q 1) • P1) q := by
    convert (P1.hasFDerivAt (x := q)).mul (P1.hasFDerivAt (x := q)) using 1
    ext v; simp [P1]; ring
  rw [hfun, ((h0.fun_add h1).fun_add ((hq0.fun_sub hq1).smul_const e2)).fderiv]

private lemma paramTangent_saddle (q : ℝ²) (i : Fin 2) :
    paramTangent (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) q i =
      if i = 0 then EuclideanSpace.single 0 1 + (2 * q 0) • EuclideanSpace.single 2 1
      else EuclideanSpace.single 1 1 - (2 * q 1) • EuclideanSpace.single 2 1 := by
  rw [paramTangent_def, fderiv_saddle_surface]
  fin_cases i <;> ext k <;> simp [sub_eq_add_neg]

/-- At `0`, the cross-product normal of `p ↦ (p 0, p 1, (p 0)^2 - (p 1)^2)` is `e₂`. -/
theorem normalCross_saddle_zero :
    normalCross (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 =
      EuclideanSpace.single (2 : Fin 3) 1 := by
  rw [normalCross_def, paramTangent_saddle, paramTangent_saddle]
  ext k; fin_cases k <;> simp [cross_apply]

/-- At `0`, the first fundamental form of the saddle surface is the identity matrix. -/
theorem firstFundForm_saddle_zero :
    firstFundForm (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [firstFundForm_apply, paramTangent_saddle, EuclideanSpace.inner_single_left,
      EuclideanSpace.single]

/-- **Positive-definite witness.** At `0`, the first fundamental form of the smooth saddle
`p ↦ (p 0, p 1, (p 0)^2 - (p 1)^2)` is positive definite. -/
theorem firstFundForm_posDef_saddle_zero :
    (firstFundForm (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0).PosDef := by
  rw [firstFundForm_saddle_zero]
  exact Matrix.PosDef.one

private lemma paramSecondDeriv_saddle_zero (i j : Fin 2) :
    paramSecondDeriv (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 i j =
      if i = 0 ∧ j = 0 then (2 : ℝ) • EuclideanSpace.single 2 1
      else if i = 1 ∧ j = 1 then (-2 : ℝ) • EuclideanSpace.single 2 1
      else 0 := by
  rw [paramSecondDeriv_def]
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  fin_cases j <;> dsimp
  · have hfun : (fun q ↦ paramTangent
        (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) q 0) =
        fun q ↦ e0 + (2 * P0 q) • e2 := by
      funext q; simp [paramTangent_saddle, e0, e2, P0]
    have hd : HasFDerivAt (fun q ↦ e0 + (2 * P0 q) • e2)
        (((2 : ℝ) • P0).smulRight e2) 0 := by
      simpa using (hasFDerivAt_const e0 0).fun_add ((P0.hasFDerivAt.const_mul 2).smul_const e2)
    rw [hfun, hd.fderiv]
    fin_cases i <;> simp [P0, e2]
  · have hfun : (fun q ↦ paramTangent
        (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) q 1) =
        fun q ↦ e1 - (2 * P1 q) • e2 := by
      funext q; simp [paramTangent_saddle, e1, e2, P1]
    have hd : HasFDerivAt (fun q ↦ e1 - (2 * P1 q) • e2)
        (-((2 : ℝ) • P1).smulRight e2) 0 := by
      simpa using (hasFDerivAt_const e1 0).fun_sub ((P1.hasFDerivAt.const_mul 2).smul_const e2)
    rw [hfun, hd.fderiv]
    fin_cases i <;> simp [P1, e2]

/-- **Negative Gaussian curvature witness.** At `0`, the smooth saddle
`p ↦ (p 0, p 1, (p 0)^2 - (p 1)^2)` has Gaussian curvature `-4`. -/
theorem gaussCurvature_saddle_zero :
    gaussCurvature (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 = -4 := by
  let S : ℝ² → ℝ³ := fun p ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]
  have hnc : normalCross S 0 ≠ 0 := by
    rw [normalCross_saddle_zero]
    intro h
    have h2 := congrArg (fun x : ℝ³ ↦ x 2) h
    simp [EuclideanSpace.single] at h2
  have hun : unitNormal S 0 = EuclideanSpace.single 2 1 := by
    rw [unitNormal_def, normalCross_saddle_zero]
    simp [EuclideanSpace.single]
  rw [gaussCurvature_eq_det_div hnc, firstFundForm_saddle_zero, Matrix.det_one, div_one,
    Matrix.det_fin_two]
  simp only [S, secondFundFormMat_apply, paramSecondDeriv_saddle_zero, hun, ↓reduceIte,
    Fin.isValue, one_ne_zero, and_self, zero_ne_one, and_true, and_false,
    inner_zero_left, mul_zero, sub_zero, real_inner_smul_left,
    EuclideanSpace.inner_single_left]
  norm_num [EuclideanSpace.single]

/-- The saddle surface `p ↦ (p 0, p 1, (p 0)^2 - (p 1)^2)` has strictly negative Gaussian
curvature at `0`. -/
theorem gaussCurvature_saddle_zero_lt_zero :
    gaussCurvature (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 < 0 := by
  rw [gaussCurvature_saddle_zero]
  norm_num

/-- **Degenerate normal-cross witness.** The singular parametrization `p ↦ ((p 0)^2, p 1, 0)`
has vanishing normal cross product at `0`. -/
theorem normalCross_degenerate_zero :
    normalCross (fun p : ℝ² ↦ toLp 2 ![p 0 ^ 2, p 1, 0]) 0 = 0 := by
  let D : ℝ² → ℝ³ := fun p ↦ toLp 2 ![p 0 ^ 2, p 1, 0]
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  have hfun : D = fun p ↦ (P0 p * P0 p) • e0 + P1 p • e1 := by
    funext p; ext k; fin_cases k <;> simp [D, P0, P1, e0, e1, sq]
  have hd0 : HasFDerivAt (fun p ↦ (P0 p * P0 p) • e0) (0 : ℝ² →L[ℝ] ℝ³) 0 := by
    simpa [P0] using ((P0.hasFDerivAt (x := 0)).mul (P0.hasFDerivAt (x := 0))).smul_const e0
  have hd1 := P1.hasFDerivAt (x := 0) |>.smul_const e1
  have hf : fderiv ℝ D 0 = P1.smulRight e1 := by
    rw [hfun, (hd0.fun_add hd1).fderiv]
    ext v k; fin_cases k <;> simp [P1, e1]
  have ht0 : paramTangent D 0 0 = 0 := by
    rw [paramTangent_def, hf]
    ext k; fin_cases k <;> simp [P1, e1]
  rw [normalCross_def, ht0]
  ext k; fin_cases k <;> simp

/-- **Non-positive-definite witness.** The singular parametrization `p ↦ ((p 0)^2, p 1, 0)` does
not have positive-definite first fundamental form at `0`. -/
theorem not_firstFundForm_posDef_degenerate_zero :
    ¬ (firstFundForm (fun p : ℝ² ↦ toLp 2 ![p 0 ^ 2, p 1, 0]) 0).PosDef := by
  rw [firstFundForm_posDef_iff_normalCross_ne_zero, not_not]
  exact normalCross_degenerate_zero

end Witnesses

end ParametricSurface

end
