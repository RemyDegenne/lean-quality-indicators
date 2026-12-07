public section

namespace Papers.arxiv_2504_19259

open Filter InformationTheory InnerProductSpace MeasureTheory Optimization Set

open scoped ENNReal Gradient Matrix MatrixOrder RealInnerProductSpace Topology

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin m)

local notation "Δ[" m "]" => Fin (m + 1) → ℝ

local notation "S[" m "]" => openSimplex m

local notation "E[" m "]" => etaDomain m

variable {n : ℕ} {p q : Δ[n]} {η : 𝔼[n]}

theorem inner_hessianMat_psi_natGradLqTheta (q : Δ[n]) (θ v : 𝔼[n]) :
    ⟪natGradLqTheta q θ, (hessianMat psi θ).toEuclideanLin v⟫_ℝ = fderiv ℝ (lossLqTheta q) θ v :=
  natGradLqTheta_def q θ ▸ inner_inv_hessian_gradient
    (isSymm_hessianMat (x := θ) (contDiff_psi.contDiffAt.of_le (by norm_num)))
    (hessianMat_psi_inv_eq θ) (hessianMat_psi_mul_hessianMat_varphi θ)

end Papers.arxiv_2504_19259
end
