module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabin Poudel, Yasemin Sengul, L. Angela
   Mihai, "Deformation localisation in stretched liquid crystal elastomers", arXiv:2406.05476
   (v1), https://arxiv.org/abs/2406.05476v1, DOI: https://doi.org/10.1007/s42558-024-00063-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05476.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shear-Striping Kinematics and Strain-Energy Derivatives in Nematic LCEs

Kinematics, reduced strain energy, and first and second partial derivatives for shear striping in
incompressible uniaxial nematic liquid crystal elastomers under uniaxial tensile stretch with
in-plane director rotation, following Section 3 of Poudel, Şengül, and
Mihai (`arXiv:2406.05476v1`).

## Main declarations

- `Papers.arxiv_2406_05476.refDirector`,
  `Papers.arxiv_2406_05476.rotDirector`,
  `Papers.arxiv_2406_05476.naturalDeformationTensor_refDirector`,
  `Papers.arxiv_2406_05476.naturalDeformationTensor_rotDirector`.
- `Papers.arxiv_2406_05476.stripeDeformationGrad`,
  `Papers.arxiv_2406_05476.stripeDeformationGrad_isVolumePreserving`,
  `Papers.arxiv_2406_05476.localElasticTensor_stripe`,
  `Papers.arxiv_2406_05476.stripeStrainEnergy`,
  `Papers.arxiv_2406_05476.lceStrainEnergy_eq_stripeStrainEnergy`.
- `Papers.arxiv_2406_05476.stripeEnergyDerivEps`,
  `Papers.arxiv_2406_05476.stripeEnergyDerivTheta`,
  `Papers.arxiv_2406_05476.hasDerivAt_stripeStrainEnergy_eps`,
  `Papers.arxiv_2406_05476.hasDerivAt_stripeStrainEnergy_theta`,
  `Papers.arxiv_2406_05476.stripeEnergyDerivEps_zero_zero`,
  `Papers.arxiv_2406_05476.stripeEnergyDerivTheta_zero_zero`,
  `Papers.arxiv_2406_05476.stripeEnergyDerivEps_zero_half_pi`,
  `Papers.arxiv_2406_05476.stripeEnergyDerivTheta_zero_half_pi`,
  `Papers.arxiv_2406_05476.hasDerivAt_stripeEnergyDerivEps_eps_zero_zero`,
  `Papers.arxiv_2406_05476.hasDerivAt_stripeEnergyDerivEps_theta_zero_zero`,
  `Papers.arxiv_2406_05476.hasDerivAt_stripeEnergyDerivTheta_theta_zero_zero`,
  `Papers.arxiv_2406_05476.hasDerivAt_stripeEnergyDerivEps_eps_zero_half_pi`,
  `Papers.arxiv_2406_05476.hasDerivAt_stripeEnergyDerivEps_theta_zero_half_pi`,
  `Papers.arxiv_2406_05476.hasDerivAt_stripeEnergyDerivTheta_theta_zero_half_pi`.

## Source correspondence

- `LCE-localisation-2024.tex` (`arXiv:2406.05476v1`), Section 3:
  equations (11)–(18), (20)–(22), and (26)–(28).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_05476

open Matrix Elasticity

/-! ### 1. Power Helpers and In-Plane Directors -/

/-- Squaring `x ^ (-1 / 2 : ℝ)` yields `x⁻¹` for positive `x`. -/
theorem rpow_neg_half_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (-1 / 2 : ℝ)) ^ 2 = x⁻¹ := by
  rw [sq, ← Real.rpow_add hx]
  norm_num [Real.rpow_neg_one]

/-- Squaring `x ^ (1 / 2 : ℝ)` yields `x` for positive `x`. -/
theorem rpow_half_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [sq, ← Real.rpow_add hx]
  norm_num

/-- Reference nematic director `n₀ = (1, 0, 0)ᵀ`. -/
def refDirector : Fin 3 → ℝ := ![1, 0, 0]

theorem refDirector_def : refDirector = ![1, 0, 0] := by simp [refDirector]

@[simp] theorem refDirector_zero : refDirector 0 = 1 := by simp [refDirector]
@[simp] theorem refDirector_one : refDirector 1 = 0 := by simp [refDirector]
@[simp] theorem refDirector_two : refDirector 2 = 0 := by simp [refDirector]

/-- Unit-length property `n₀ ⬝ᵥ n₀ = 1` of the reference director. -/
theorem refDirector_dot_self : refDirector ⬝ᵥ refDirector = 1 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- Rotated in-plane nematic director `n(θ) = (cos θ, sin θ, 0)ᵀ`. -/
noncomputable def rotDirector (θ : ℝ) : Fin 3 → ℝ := ![Real.cos θ, Real.sin θ, 0]

theorem rotDirector_def (θ : ℝ) : rotDirector θ = ![Real.cos θ, Real.sin θ, 0] := by
  simp [rotDirector]

@[simp] theorem rotDirector_zero (θ : ℝ) : rotDirector θ 0 = Real.cos θ := by simp [rotDirector]
@[simp] theorem rotDirector_one (θ : ℝ) : rotDirector θ 1 = Real.sin θ := by simp [rotDirector]
@[simp] theorem rotDirector_two (θ : ℝ) : rotDirector θ 2 = 0 := by simp [rotDirector]

/-- Unit-length property `n(θ) ⬝ᵥ n(θ) = 1` of the rotated director. -/
theorem rotDirector_dot_self (θ : ℝ) : rotDirector θ ⬝ᵥ rotDirector θ = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, rotDirector_zero, rotDirector_one, rotDirector_two,
    mul_zero, add_zero]
  simpa [sq] using Real.cos_sq_add_sin_sq θ

/-! ### 2. Natural Deformation Tensors, Shear Gradient, and Reduced Energy -/

private lemma mat3_ext {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j
  match i, j with
  | 0, 0 => exact h00 | 0, 1 => exact h01 | 0, 2 => exact h02
  | 1, 0 => exact h10 | 1, 1 => exact h11 | 1, 2 => exact h12
  | 2, 0 => exact h20 | 2, 1 => exact h21 | 2, 2 => exact h22

/-- Matrix representation of the reference natural deformation tensor `G₀ = G(a, n₀)`. -/
theorem naturalDeformationTensor_refDirector (a : ℝ) :
    naturalDeformationTensor a refDirector =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => a ^ (1 / 3 : ℝ)
        | 1, 1 => a ^ (-1 / 6 : ℝ)
        | 2, 2 => a ^ (-1 / 6 : ℝ)
        | _, _ => 0 := by
  apply mat3_ext <;>
    simp [naturalDeformationTensor_apply]

/-- Matrix representation of the current natural deformation tensor `G = G(a, n(θ))`. -/
theorem naturalDeformationTensor_rotDirector (a θ : ℝ) :
    naturalDeformationTensor a (rotDirector θ) =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => a ^ (-1 / 6 : ℝ) + (a ^ (1 / 3 : ℝ) - a ^ (-1 / 6 : ℝ)) * Real.cos θ ^ 2
        | 0, 1 => (a ^ (1 / 3 : ℝ) - a ^ (-1 / 6 : ℝ)) * Real.sin θ * Real.cos θ
        | 1, 0 => (a ^ (1 / 3 : ℝ) - a ^ (-1 / 6 : ℝ)) * Real.sin θ * Real.cos θ
        | 1, 1 => a ^ (-1 / 6 : ℝ) + (a ^ (1 / 3 : ℝ) - a ^ (-1 / 6 : ℝ)) * Real.sin θ ^ 2
        | 2, 2 => a ^ (-1 / 6 : ℝ)
        | _, _ => 0 := by
  apply mat3_ext <;>
    simp only [naturalDeformationTensor_apply, rotDirector_zero, rotDirector_one, rotDirector_two,
      Matrix.of_apply, Matrix.one_apply, Fin.reduceEq, ite_true, ite_false] <;>
    ring

/-- Perturbed uniaxial deformation gradient `F(λ, ε)` with transverse shear `ε`. -/
noncomputable def stripeDeformationGrad (lam ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => lam ^ (-1 / 2 : ℝ)
    | 1, 0 => ε
    | 1, 1 => lam
    | 2, 2 => lam ^ (-1 / 2 : ℝ)
    | _, _ => 0

theorem stripeDeformationGrad_def (lam ε : ℝ) :
    stripeDeformationGrad lam ε =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => lam ^ (-1 / 2 : ℝ)
        | 1, 0 => ε
        | 1, 1 => lam
        | 2, 2 => lam ^ (-1 / 2 : ℝ)
        | _, _ => 0 := by
  simp only [stripeDeformationGrad]
  rfl

@[simp]
theorem stripeDeformationGrad_apply (lam ε : ℝ) (i j : Fin 3) :
    stripeDeformationGrad lam ε i j =
      match i, j with
      | 0, 0 => lam ^ (-1 / 2 : ℝ)
      | 1, 0 => ε
      | 1, 1 => lam
      | 2, 2 => lam ^ (-1 / 2 : ℝ)
      | _, _ => 0 := by
  simp only [stripeDeformationGrad, Matrix.of_apply]
  rfl

private lemma rpow_neg_half_sq_mul_self {x : ℝ} (hx : 0 < x) :
    x ^ (-1 / 2 : ℝ) * x * x ^ (-1 / 2 : ℝ) = 1 := by
  have h1 : x ^ (-1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) = x⁻¹ := by
    rw [← Real.rpow_add hx]
    norm_num [Real.rpow_neg_one]
  calc
    x ^ (-1 / 2 : ℝ) * x * x ^ (-1 / 2 : ℝ) =
        x ^ (-1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) * x := by ring
    _ = x⁻¹ * x := by rw [h1]
    _ = 1 := inv_mul_cancel₀ hx.ne'

/-- The perturbed shear deformation gradient `F(λ, ε)` is volume-preserving for `λ > 0`. -/
theorem stripeDeformationGrad_isVolumePreserving {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) :
    IsVolumePreserving (stripeDeformationGrad lam ε) := by
  rw [isVolumePreserving_iff, Matrix.det_fin_three]
  simp only [stripeDeformationGrad_apply, Fin.isValue, mul_zero, zero_mul, sub_zero, add_zero]
  exact rpow_neg_half_sq_mul_self hlam

private lemma rpow_eq_sixth_pow {a : ℝ} (ha : 0 < a) (q : ℝ) :
    a ^ q = (a ^ (1 / 6 : ℝ)) ^ (6 * q) := by
  rw [← Real.rpow_mul ha.le]
  congr 1
  ring

/-- Explicit matrix representation of the local elastic deformation tensor `A = G⁻¹ F G₀`
for `a > 0`. -/
theorem localElasticTensor_stripe {a : ℝ} (ha : 0 < a) (lam ε θ : ℝ) :
    localElasticTensor (naturalDeformationTensor a refDirector)
      (naturalDeformationTensor a (rotDirector θ)) (stripeDeformationGrad lam ε) =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => lam ^ (-1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * Real.sin θ ^ 2 + Real.cos θ ^ 2) +
            ε * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ
        | 0, 1 => lam * (a ^ (-1 / 2 : ℝ) - 1) * Real.sin θ * Real.cos θ
        | 1, 0 => lam ^ (-1 / 2 : ℝ) * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ +
            ε * (Real.sin θ ^ 2 + a ^ (1 / 2 : ℝ) * Real.cos θ ^ 2)
        | 1, 1 => lam * (a ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2 + Real.cos θ ^ 2)
        | 2, 2 => lam ^ (-1 / 2 : ℝ)
        | _, _ => 0 := by
  rw [localElasticTensor_def, naturalDeformationTensor_inv ha (rotDirector_dot_self θ),
    naturalDeformationTensor_rotDirector, naturalDeformationTensor_refDirector,
    stripeDeformationGrad_def]
  set s := a ^ (1 / 6 : ℝ)
  have hs : s ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have ha1 : a ^ (1 / 3 : ℝ) = s ^ 2 := by
    rw [rpow_eq_sixth_pow ha (1 / 3 : ℝ), show (6 : ℝ) * (1 / 3 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  have ha2 : a ^ (-1 / 6 : ℝ) = s⁻¹ := by
    rw [rpow_eq_sixth_pow ha (-1 / 6 : ℝ), show (6 : ℝ) * (-1 / 6 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have ha3 : a ^ (1 / 2 : ℝ) = s ^ 3 := by
    rw [rpow_eq_sixth_pow ha (1 / 2 : ℝ), show (6 : ℝ) * (1 / 2 : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
  have ha4 : a ^ (-1 / 2 : ℝ) = s⁻¹ ^ 3 := by
    rw [rpow_eq_sixth_pow ha (-1 / 2 : ℝ), show (6 : ℝ) * (-1 / 2 : ℝ) = -(3 : ℕ) by norm_num,
      Real.rpow_neg (Real.rpow_nonneg ha.le _), Real.rpow_natCast, inv_pow]
  have ha5 : a⁻¹ ^ (1 / 3 : ℝ) = s⁻¹ ^ 2 := by
    rw [Real.inv_rpow ha.le, ha1, inv_pow]
  have ha6 : a⁻¹ ^ (-1 / 6 : ℝ) = s := by
    rw [Real.inv_rpow ha.le, ha2, inv_inv]
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 :=
    eq_sub_of_add_eq' (Real.cos_sq_add_sin_sq θ)
  apply mat3_ext <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      ha1, ha2, ha3, ha4, ha5, ha6, hsin_sq] <;>
    field_simp <;>
    ring

/-- Reduced two-network strain-energy function `w(λ, ε, θ)` for shear striping. -/
noncomputable def stripeStrainEnergy (μ₁ μ₂ a lam ε θ : ℝ) : ℝ :=
  (μ₁ / 2) * (lam ^ 2 + 2 * lam⁻¹ + ε ^ 2 - 3) +
    (μ₂ / 2) * ((lam ^ (-1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * Real.sin θ ^ 2 + Real.cos θ ^ 2) +
        ε * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ) ^ 2 +
      (lam ^ (-1 / 2 : ℝ) * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ +
        ε * (Real.sin θ ^ 2 + a ^ (1 / 2 : ℝ) * Real.cos θ ^ 2)) ^ 2 +
      (lam * (a ^ (-1 / 2 : ℝ) - 1) * Real.sin θ * Real.cos θ) ^ 2 +
      (lam * (a ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2 + Real.cos θ ^ 2)) ^ 2 + lam⁻¹ - 3)

theorem stripeStrainEnergy_def (μ₁ μ₂ a lam ε θ : ℝ) :
    stripeStrainEnergy μ₁ μ₂ a lam ε θ =
      (μ₁ / 2) * (lam ^ 2 + 2 * lam⁻¹ + ε ^ 2 - 3) +
        (μ₂ / 2) * ((lam ^ (-1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * Real.sin θ ^ 2 + Real.cos θ ^ 2) +
            ε * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ) ^ 2 +
          (lam ^ (-1 / 2 : ℝ) * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ +
            ε * (Real.sin θ ^ 2 + a ^ (1 / 2 : ℝ) * Real.cos θ ^ 2)) ^ 2 +
          (lam * (a ^ (-1 / 2 : ℝ) - 1) * Real.sin θ * Real.cos θ) ^ 2 +
          (lam * (a ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2 + Real.cos θ ^ 2)) ^ 2 + lam⁻¹ - 3) := by
  simp [stripeStrainEnergy]

/-- Evaluation of `lceStrainEnergy` on the shear-striping deformation gradient and rotated
director yields `stripeStrainEnergy` for `a > 0` and `λ > 0`. -/
theorem lceStrainEnergy_eq_stripeStrainEnergy {μ₁ μ₂ a lam ε θ : ℝ} (ha : 0 < a)
    (hlam : 0 < lam) :
    lceStrainEnergy μ₁ μ₂ (stripeDeformationGrad lam ε)
      (naturalDeformationTensor a refDirector) (naturalDeformationTensor a (rotDirector θ)) =
      stripeStrainEnergy μ₁ μ₂ a lam ε θ := by
  rw [lceStrainEnergy_eq_trace, localElasticTensor_stripe ha, stripeStrainEnergy_def]
  have hlam_sq : (lam ^ (-1 / 2 : ℝ)) ^ 2 = lam⁻¹ := rpow_neg_half_sq hlam
  have htrF :
      (stripeDeformationGrad lam ε * (stripeDeformationGrad lam ε)ᵀ).trace =
        lam ^ 2 + 2 * lam⁻¹ + ε ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.transpose_apply, stripeDeformationGrad_apply]
    calc
      _ = (lam ^ (-1 / 2 : ℝ)) ^ 2 + ε ^ 2 + lam ^ 2 + (lam ^ (-1 / 2 : ℝ)) ^ 2 := by ring
      _ = lam ^ 2 + 2 * lam⁻¹ + ε ^ 2 := by rw [hlam_sq]; ring
  set a00 := lam ^ (-1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * Real.sin θ ^ 2 + Real.cos θ ^ 2) +
    ε * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ
  set a01 := lam * (a ^ (-1 / 2 : ℝ) - 1) * Real.sin θ * Real.cos θ
  set a10 := lam ^ (-1 / 2 : ℝ) * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ +
    ε * (Real.sin θ ^ 2 + a ^ (1 / 2 : ℝ) * Real.cos θ ^ 2)
  set a11 := lam * (a ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2 + Real.cos θ ^ 2)
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a00
      | 0, 1 => a01
      | 1, 0 => a10
      | 1, 1 => a11
      | 2, 2 => lam ^ (-1 / 2 : ℝ)
      | _, _ => 0
  have htrA : (A * Aᵀ).trace = a00 ^ 2 + a10 ^ 2 + a01 ^ 2 + a11 ^ 2 + lam⁻¹ := by
    simp only [A, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply]
    calc
      _ = a00 ^ 2 + a10 ^ 2 + a01 ^ 2 + a11 ^ 2 + (lam ^ (-1 / 2 : ℝ)) ^ 2 := by ring
      _ = a00 ^ 2 + a10 ^ 2 + a01 ^ 2 + a11 ^ 2 + lam⁻¹ := by rw [hlam_sq]
  rw [htrF]
  change (μ₁ / 2) * (lam ^ 2 + 2 * lam⁻¹ + ε ^ 2 - 3) +
      (μ₂ / 2) * ((A * Aᵀ).trace - 3) = _
  rw [htrA]

/-! ### 3. First & Second Partial Derivatives and Trivial Equilibria -/

/-- Partial derivative `∂w / ∂ε` of the shear-striping strain energy. -/
noncomputable def stripeEnergyDerivEps (μ₁ μ₂ a lam ε θ : ℝ) : ℝ :=
  μ₁ * ε +
    μ₂ * ((lam ^ (-1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * Real.sin θ ^ 2 + Real.cos θ ^ 2) +
        ε * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ) *
        (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ +
      (lam ^ (-1 / 2 : ℝ) * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ +
        ε * (Real.sin θ ^ 2 + a ^ (1 / 2 : ℝ) * Real.cos θ ^ 2)) *
        (Real.sin θ ^ 2 + a ^ (1 / 2 : ℝ) * Real.cos θ ^ 2))

theorem stripeEnergyDerivEps_def (μ₁ μ₂ a lam ε θ : ℝ) :
    stripeEnergyDerivEps μ₁ μ₂ a lam ε θ =
      μ₁ * ε +
        μ₂ * ((lam ^ (-1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * Real.sin θ ^ 2 + Real.cos θ ^ 2) +
            ε * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ) *
            (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ +
          (lam ^ (-1 / 2 : ℝ) * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ +
            ε * (Real.sin θ ^ 2 + a ^ (1 / 2 : ℝ) * Real.cos θ ^ 2)) *
            (Real.sin θ ^ 2 + a ^ (1 / 2 : ℝ) * Real.cos θ ^ 2)) := by
  simp [stripeEnergyDerivEps]

/-- Partial derivative `∂w / ∂θ` of the shear-striping strain energy. -/
noncomputable def stripeEnergyDerivTheta (μ₂ a lam ε θ : ℝ) : ℝ :=
  μ₂ * ((a ^ (1 / 2 : ℝ) - 1) * (2 * lam ^ (-1 / 2 : ℝ) * Real.sin θ * Real.cos θ +
      ε * (Real.sin θ ^ 2 - Real.cos θ ^ 2)) *
      (lam ^ (-1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * Real.sin θ ^ 2 + Real.cos θ ^ 2) +
        ε * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ) +
    (a ^ (1 / 2 : ℝ) - 1) * (lam ^ (-1 / 2 : ℝ) * (Real.sin θ ^ 2 - Real.cos θ ^ 2) -
      2 * ε * Real.sin θ * Real.cos θ) *
      (lam ^ (-1 / 2 : ℝ) * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ +
        ε * (Real.sin θ ^ 2 + a ^ (1 / 2 : ℝ) * Real.cos θ ^ 2)) +
    lam ^ 2 * (a⁻¹ - 1) * Real.sin θ * Real.cos θ)

theorem stripeEnergyDerivTheta_def (μ₂ a lam ε θ : ℝ) :
    stripeEnergyDerivTheta μ₂ a lam ε θ =
      μ₂ * ((a ^ (1 / 2 : ℝ) - 1) * (2 * lam ^ (-1 / 2 : ℝ) * Real.sin θ * Real.cos θ +
          ε * (Real.sin θ ^ 2 - Real.cos θ ^ 2)) *
          (lam ^ (-1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * Real.sin θ ^ 2 + Real.cos θ ^ 2) +
            ε * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ) +
        (a ^ (1 / 2 : ℝ) - 1) * (lam ^ (-1 / 2 : ℝ) * (Real.sin θ ^ 2 - Real.cos θ ^ 2) -
          2 * ε * Real.sin θ * Real.cos θ) *
          (lam ^ (-1 / 2 : ℝ) * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ +
            ε * (Real.sin θ ^ 2 + a ^ (1 / 2 : ℝ) * Real.cos θ ^ 2)) +
        lam ^ 2 * (a⁻¹ - 1) * Real.sin θ * Real.cos θ) := by
  simp [stripeEnergyDerivTheta]

/-- Exact `ε`-derivative of `stripeStrainEnergy`. -/
theorem hasDerivAt_stripeStrainEnergy_eps (μ₁ μ₂ a lam ε θ : ℝ) :
    HasDerivAt (fun s ↦ stripeStrainEnergy μ₁ μ₂ a lam s θ)
      (stripeEnergyDerivEps μ₁ μ₂ a lam ε θ) ε := by
  simp_rw [stripeStrainEnergy_def]
  have h1 : HasDerivAt (fun s ↦ lam ^ 2 + 2 * lam⁻¹ + s ^ 2 - 3) (2 * ε) ε := by
    have hp := (hasDerivAt_id' ε).fun_pow 2
    refine (((hp.const_add (lam ^ 2 + 2 * lam⁻¹)).sub_const 3)).congr_deriv ?_
    ring
  set c0 := lam ^ (-1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * Real.sin θ ^ 2 + Real.cos θ ^ 2)
  set c1 := (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ
  set d0 := lam ^ (-1 / 2 : ℝ) * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ
  set d1 := Real.sin θ ^ 2 + a ^ (1 / 2 : ℝ) * Real.cos θ ^ 2
  have h2 : HasDerivAt (fun s ↦ (c0 + s * c1) ^ 2) (2 * (c0 + ε * c1) * c1) ε := by
    have hl : HasDerivAt (fun s ↦ c0 + s * c1) (0 + (1 * c1)) ε :=
      (hasDerivAt_const ε c0).fun_add ((hasDerivAt_id' ε).mul_const c1)
    refine (hl.fun_pow 2).congr_deriv ?_
    ring
  have h3 : HasDerivAt (fun s ↦ (d0 + s * d1) ^ 2) (2 * (d0 + ε * d1) * d1) ε := by
    have hl : HasDerivAt (fun s ↦ d0 + s * d1) (0 + (1 * d1)) ε :=
      (hasDerivAt_const ε d0).fun_add ((hasDerivAt_id' ε).mul_const d1)
    refine (hl.fun_pow 2).congr_deriv ?_
    ring
  set hc3 := (lam * (a ^ (-1 / 2 : ℝ) - 1) * Real.sin θ * Real.cos θ) ^ 2
  set hc4 := (lam * (a ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2 + Real.cos θ ^ 2)) ^ 2
  have h23 : HasDerivAt
      (fun s ↦ (c0 + s * c1) ^ 2 + (d0 + s * d1) ^ 2 + hc3 + hc4 + (lam⁻¹ - 3))
      (2 * (c0 + ε * c1) * c1 + 2 * (d0 + ε * d1) * d1) ε := by
    have hsum := (((h2.fun_add h3).add_const hc3).add_const hc4).add_const (lam⁻¹ - 3)
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    ring
  have htot := (h1.const_mul (μ₁ / 2)).fun_add (h23.const_mul (μ₂ / 2))
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only [c0, c1, d0, d1, hc3, hc4]
    ring
  · rw [stripeEnergyDerivEps_def]
    dsimp only [c0, c1, d0, d1]
    ring

private lemma hasDerivAt_sin_mul_cos (θ : ℝ) :
    HasDerivAt (fun φ ↦ Real.sin φ * Real.cos φ) (Real.cos θ ^ 2 - Real.sin θ ^ 2) θ := by
  refine ((Real.hasDerivAt_sin θ).fun_mul (Real.hasDerivAt_cos θ)).congr_deriv ?_
  ring

/-- Exact `θ`-derivative of `stripeStrainEnergy` for `a > 0`. -/
theorem hasDerivAt_stripeStrainEnergy_theta (μ₁ μ₂ : ℝ) {a : ℝ} (ha : 0 < a) (lam ε θ : ℝ) :
    HasDerivAt (fun φ ↦ stripeStrainEnergy μ₁ μ₂ a lam ε φ)
      (stripeEnergyDerivTheta μ₂ a lam ε θ) θ := by
  simp_rw [stripeStrainEnergy_def]
  have hsin := Real.hasDerivAt_sin θ
  have hcos := Real.hasDerivAt_cos θ
  have hsin2 : HasDerivAt (fun φ ↦ Real.sin φ ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    refine (hsin.fun_pow 2).congr_deriv ?_
    ring
  have hcos2 : HasDerivAt (fun φ ↦ Real.cos φ ^ 2) (-2 * Real.sin θ * Real.cos θ) θ := by
    refine (hcos.fun_pow 2).congr_deriv ?_
    ring
  have hsincos := hasDerivAt_sin_mul_cos θ
  set p1 := fun φ ↦ lam ^ (-1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * Real.sin φ ^ 2 + Real.cos φ ^ 2) +
    ε * (1 - a ^ (1 / 2 : ℝ)) * Real.sin φ * Real.cos φ
  set p1' := (a ^ (1 / 2 : ℝ) - 1) * (2 * lam ^ (-1 / 2 : ℝ) * Real.sin θ * Real.cos θ +
    ε * (Real.sin θ ^ 2 - Real.cos θ ^ 2))
  have hp1 : HasDerivAt p1 p1' θ := by
    have h1 := ((hsin2.const_mul (a ^ (1 / 2 : ℝ))).fun_add hcos2).const_mul (lam ^ (-1 / 2 : ℝ))
    have h2 := hsincos.const_mul (ε * (1 - a ^ (1 / 2 : ℝ)))
    refine ((h1.fun_add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun φ ↦ ?_)).congr_deriv ?_
    · dsimp only [p1]; ring
    · dsimp only [p1']; ring
  set p2 := fun φ ↦ lam ^ (-1 / 2 : ℝ) * (1 - a ^ (1 / 2 : ℝ)) * Real.sin φ * Real.cos φ +
    ε * (Real.sin φ ^ 2 + a ^ (1 / 2 : ℝ) * Real.cos φ ^ 2)
  set p2' := (a ^ (1 / 2 : ℝ) - 1) * (lam ^ (-1 / 2 : ℝ) * (Real.sin θ ^ 2 - Real.cos θ ^ 2) -
    2 * ε * Real.sin θ * Real.cos θ)
  have hp2 : HasDerivAt p2 p2' θ := by
    have h1 := hsincos.const_mul (lam ^ (-1 / 2 : ℝ) * (1 - a ^ (1 / 2 : ℝ)))
    have h2 := (hsin2.fun_add (hcos2.const_mul (a ^ (1 / 2 : ℝ)))).const_mul ε
    refine ((h1.fun_add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun φ ↦ ?_)).congr_deriv ?_
    · dsimp only [p2]; ring
    · dsimp only [p2']; ring
  set p3 := fun φ ↦ lam * (a ^ (-1 / 2 : ℝ) - 1) * Real.sin φ * Real.cos φ
  have hp3 : HasDerivAt p3
      (lam * (a ^ (-1 / 2 : ℝ) - 1) * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ := by
    refine (hsincos.const_mul (lam * (a ^ (-1 / 2 : ℝ) - 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun φ ↦ ?_)
    dsimp only [p3]; ring
  set p4 := fun φ ↦ lam * (a ^ (-1 / 2 : ℝ) * Real.sin φ ^ 2 + Real.cos φ ^ 2)
  have hp4 : HasDerivAt p4
      (lam * (a ^ (-1 / 2 : ℝ) - 1) * (2 * Real.sin θ * Real.cos θ)) θ := by
    have h := ((hsin2.const_mul (a ^ (-1 / 2 : ℝ))).fun_add hcos2).const_mul lam
    refine h.congr_deriv ?_
    ring
  have hsq1 : HasDerivAt (fun φ ↦ p1 φ ^ 2) (2 * p1 θ * p1') θ := by
    refine (hp1.fun_pow 2).congr_deriv ?_; ring
  have hsq2 : HasDerivAt (fun φ ↦ p2 φ ^ 2) (2 * p2 θ * p2') θ := by
    refine (hp2.fun_pow 2).congr_deriv ?_; ring
  have hsq3 : HasDerivAt (fun φ ↦ p3 φ ^ 2)
      (2 * p3 θ * (lam * (a ^ (-1 / 2 : ℝ) - 1) * (Real.cos θ ^ 2 - Real.sin θ ^ 2))) θ := by
    refine (hp3.fun_pow 2).congr_deriv ?_; ring
  have hsq4 : HasDerivAt (fun φ ↦ p4 φ ^ 2)
      (2 * p4 θ * (lam * (a ^ (-1 / 2 : ℝ) - 1) * (2 * Real.sin θ * Real.cos θ))) θ := by
    refine (hp4.fun_pow 2).congr_deriv ?_; ring
  have htot :=
    (((((hsq1.fun_add hsq2).fun_add hsq3).fun_add hsq4).add_const (lam⁻¹ - 3)).const_mul
      (μ₂ / 2)).const_add ((μ₁ / 2) * (lam ^ 2 + 2 * lam⁻¹ + ε ^ 2 - 3))
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 :=
    eq_sub_of_add_eq' (Real.cos_sq_add_sin_sq θ)
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun φ ↦ ?_)).congr_deriv ?_
  · dsimp only [p1, p2, p3, p4]; ring
  · rw [stripeEnergyDerivTheta_def]
    dsimp only [p1, p2, p3, p4, p1', p2']
    rw [← rpow_neg_half_sq ha, hsin_sq]
    ring

@[simp]
theorem stripeEnergyDerivEps_zero_zero (μ₁ μ₂ a lam : ℝ) :
    stripeEnergyDerivEps μ₁ μ₂ a lam 0 0 = 0 := by
  simp [stripeEnergyDerivEps_def]

@[simp]
theorem stripeEnergyDerivTheta_zero_zero (μ₂ a lam : ℝ) :
    stripeEnergyDerivTheta μ₂ a lam 0 0 = 0 := by
  simp [stripeEnergyDerivTheta_def]

@[simp]
theorem stripeEnergyDerivEps_zero_half_pi (μ₁ μ₂ a lam : ℝ) :
    stripeEnergyDerivEps μ₁ μ₂ a lam 0 (Real.pi / 2) = 0 := by
  simp [stripeEnergyDerivEps_def]

@[simp]
theorem stripeEnergyDerivTheta_zero_half_pi (μ₂ a lam : ℝ) :
    stripeEnergyDerivTheta μ₂ a lam 0 (Real.pi / 2) = 0 := by
  simp [stripeEnergyDerivTheta_def]

/-- Second partial derivative `∂²w / ∂ε² (λ, 0, 0) = μ⁽¹⁾ + μ⁽²⁾ a`. -/
theorem hasDerivAt_stripeEnergyDerivEps_eps_zero_zero (μ₁ μ₂ : ℝ) {a : ℝ} (ha : 0 < a)
    (lam : ℝ) :
    HasDerivAt (fun ε ↦ stripeEnergyDerivEps μ₁ μ₂ a lam ε 0) (μ₁ + μ₂ * a) 0 := by
  have heq : (fun ε ↦ stripeEnergyDerivEps μ₁ μ₂ a lam ε 0) =
      fun ε ↦ (μ₁ + μ₂ * (a ^ (1 / 2 : ℝ)) ^ 2) * ε := by
    ext ε
    simp only [stripeEnergyDerivEps_def, Real.sin_zero, Real.cos_zero]
    ring
  rw [heq, rpow_half_sq ha]
  simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (μ₁ + μ₂ * a)

private lemma stripeEnergyDerivEps_zero_eps (μ₁ μ₂ : ℝ) {a : ℝ} (ha : 0 < a) (lam : ℝ) :
    (fun θ ↦ stripeEnergyDerivEps μ₁ μ₂ a lam 0 θ) =
      fun θ ↦ μ₂ * lam ^ (-1 / 2 : ℝ) * (1 - a) * (Real.sin θ * Real.cos θ) := by
  ext θ
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 :=
    eq_sub_of_add_eq' (Real.cos_sq_add_sin_sq θ)
  simp only [stripeEnergyDerivEps_def]
  calc
    _ = μ₂ * lam ^ (-1 / 2 : ℝ) * (1 - (a ^ (1 / 2 : ℝ)) ^ 2) * (Real.sin θ * Real.cos θ) := by
      rw [hsin_sq]; ring
    _ = μ₂ * lam ^ (-1 / 2 : ℝ) * (1 - a) * (Real.sin θ * Real.cos θ) := by
      rw [rpow_half_sq ha]

private lemma stripeEnergyDerivTheta_zero_eps (μ₂ : ℝ) {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    (fun θ ↦ stripeEnergyDerivTheta μ₂ a lam 0 θ) =
      fun θ ↦ μ₂ * (lam ^ 2 - lam⁻¹ * a) * (a⁻¹ - 1) * (Real.sin θ * Real.cos θ) := by
  ext θ
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 :=
    eq_sub_of_add_eq' (Real.cos_sq_add_sin_sq θ)
  have ha0 : a ≠ 0 := ha.ne'
  simp only [stripeEnergyDerivTheta_def]
  have h1 : (lam ^ (-1 / 2 : ℝ)) ^ 2 = lam⁻¹ := rpow_neg_half_sq hlam
  have h2 : (a ^ (1 / 2 : ℝ)) ^ 2 = a := rpow_half_sq ha
  calc
    μ₂ * ((a ^ (1 / 2 : ℝ) - 1) * (2 * lam ^ (-1 / 2 : ℝ) * Real.sin θ * Real.cos θ +
          0 * (Real.sin θ ^ 2 - Real.cos θ ^ 2)) *
          (lam ^ (-1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * Real.sin θ ^ 2 + Real.cos θ ^ 2) +
            0 * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ) +
        (a ^ (1 / 2 : ℝ) - 1) * (lam ^ (-1 / 2 : ℝ) * (Real.sin θ ^ 2 - Real.cos θ ^ 2) -
          2 * 0 * Real.sin θ * Real.cos θ) *
          (lam ^ (-1 / 2 : ℝ) * (1 - a ^ (1 / 2 : ℝ)) * Real.sin θ * Real.cos θ +
            0 * (Real.sin θ ^ 2 + a ^ (1 / 2 : ℝ) * Real.cos θ ^ 2)) +
        lam ^ 2 * (a⁻¹ - 1) * Real.sin θ * Real.cos θ) =
      μ₂ * ((lam ^ (-1 / 2 : ℝ)) ^ 2 * ((a ^ (1 / 2 : ℝ)) ^ 2 - 1) +
        lam ^ 2 * (a⁻¹ - 1)) * (Real.sin θ * Real.cos θ) := by rw [hsin_sq]; ring
    _ = μ₂ * (lam⁻¹ * (a - 1) + lam ^ 2 * (a⁻¹ - 1)) * (Real.sin θ * Real.cos θ) := by
      rw [h1, h2]
    _ = μ₂ * (lam ^ 2 - lam⁻¹ * a) * (a⁻¹ - 1) * (Real.sin θ * Real.cos θ) := by
      field_simp; ring

/-- Mixed partial derivative `∂²w / ∂ε∂θ (λ, 0, 0) = μ⁽²⁾ λ^(-1/2) (1 - a)`. -/
theorem hasDerivAt_stripeEnergyDerivEps_theta_zero_zero (μ₁ μ₂ : ℝ) {a : ℝ} (ha : 0 < a)
    (lam : ℝ) :
    HasDerivAt (fun θ ↦ stripeEnergyDerivEps μ₁ μ₂ a lam 0 θ)
      (μ₂ * lam ^ (-1 / 2 : ℝ) * (1 - a)) 0 := by
  rw [stripeEnergyDerivEps_zero_eps μ₁ μ₂ ha lam]
  have hsincos : HasDerivAt (fun θ ↦ Real.sin θ * Real.cos θ) 1 0 := by
    simpa using hasDerivAt_sin_mul_cos 0
  simpa using hsincos.const_mul (μ₂ * lam ^ (-1 / 2 : ℝ) * (1 - a))

/-- Second partial derivative `∂²w / ∂θ² (λ, 0, 0) = μ⁽²⁾ (λ² - λ⁻¹ a)(a⁻¹ - 1)`. -/
theorem hasDerivAt_stripeEnergyDerivTheta_theta_zero_zero (μ₂ : ℝ) {a lam : ℝ} (ha : 0 < a)
    (hlam : 0 < lam) :
    HasDerivAt (fun θ ↦ stripeEnergyDerivTheta μ₂ a lam 0 θ)
      (μ₂ * (lam ^ 2 - lam⁻¹ * a) * (a⁻¹ - 1)) 0 := by
  rw [stripeEnergyDerivTheta_zero_eps μ₂ ha hlam]
  have hsincos : HasDerivAt (fun θ ↦ Real.sin θ * Real.cos θ) 1 0 := by
    simpa using hasDerivAt_sin_mul_cos 0
  simpa using hsincos.const_mul (μ₂ * (lam ^ 2 - lam⁻¹ * a) * (a⁻¹ - 1))

/-- Second partial derivative `∂²w / ∂ε² (λ, 0, π/2) = μ⁽¹⁾ + μ⁽²⁾`. -/
theorem hasDerivAt_stripeEnergyDerivEps_eps_zero_half_pi (μ₁ μ₂ a lam : ℝ) :
    HasDerivAt (fun ε ↦ stripeEnergyDerivEps μ₁ μ₂ a lam ε (Real.pi / 2)) (μ₁ + μ₂) 0 := by
  have heq : (fun ε ↦ stripeEnergyDerivEps μ₁ μ₂ a lam ε (Real.pi / 2)) =
      fun ε ↦ (μ₁ + μ₂) * ε := by
    ext ε
    simp only [stripeEnergyDerivEps_def, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  rw [heq]
  simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (μ₁ + μ₂)

/-- Mixed partial derivative `∂²w / ∂ε∂θ (λ, 0, π/2) = μ⁽²⁾ λ^(-1/2) (a - 1)`. -/
theorem hasDerivAt_stripeEnergyDerivEps_theta_zero_half_pi (μ₁ μ₂ : ℝ) {a : ℝ} (ha : 0 < a)
    (lam : ℝ) :
    HasDerivAt (fun θ ↦ stripeEnergyDerivEps μ₁ μ₂ a lam 0 θ)
      (μ₂ * lam ^ (-1 / 2 : ℝ) * (a - 1)) (Real.pi / 2) := by
  rw [stripeEnergyDerivEps_zero_eps μ₁ μ₂ ha lam]
  have hsincos : HasDerivAt (fun θ ↦ Real.sin θ * Real.cos θ) (-1) (Real.pi / 2) := by
    simpa using hasDerivAt_sin_mul_cos (Real.pi / 2)
  refine (hsincos.const_mul (μ₂ * lam ^ (-1 / 2 : ℝ) * (1 - a))).congr_deriv ?_
  ring

/-- Second partial derivative `∂²w / ∂θ² (λ, 0, π/2) = μ⁽²⁾ (λ² - λ⁻¹ a)(1 - a⁻¹)`. -/
theorem hasDerivAt_stripeEnergyDerivTheta_theta_zero_half_pi (μ₂ : ℝ) {a lam : ℝ} (ha : 0 < a)
    (hlam : 0 < lam) :
    HasDerivAt (fun θ ↦ stripeEnergyDerivTheta μ₂ a lam 0 θ)
      (μ₂ * (lam ^ 2 - lam⁻¹ * a) * (1 - a⁻¹)) (Real.pi / 2) := by
  rw [stripeEnergyDerivTheta_zero_eps μ₂ ha hlam]
  have hsincos : HasDerivAt (fun θ ↦ Real.sin θ * Real.cos θ) (-1) (Real.pi / 2) := by
    simpa using hasDerivAt_sin_mul_cos (Real.pi / 2)
  refine (hsincos.const_mul (μ₂ * (lam ^ 2 - lam⁻¹ * a) * (a⁻¹ - 1))).congr_deriv ?_
  ring

end Papers.arxiv_2406_05476
