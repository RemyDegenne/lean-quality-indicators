public section

namespace Papers.arxiv_2210_09044

open Matrix MeasureTheory ProbabilityTheory

open scoped Topology

section OptimalSolutionUpdateAndPushforward

variable {ιm ιn ιN : Type*} [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
  [Fintype ιN]

theorem map_updatedController_gibbsPosterior (J : (ιm → ℝ) → (ιn → ℝ) → ℝ)
    (STilde : (ιn → ℝ) → (ιm → ℝ)) {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ)
    (yData : ιN → ιm → ℝ) {ζ α : ℝ} (hζ : ζ ≠ 0) (hα : 0 < α) :
    let Mθ := priorPrecision L M_z zTilde ζ
    let A := obsMatrix ιm M_z zData
    let b := stackedObs yData
    let K := (hessZZ J STilde M_z zTilde 0)⁻¹ * mixedSensitivityMatrix J STilde M_z zTilde
    (ProbabilityTheory.gibbsPosterior (ProbabilityTheory.multivariateGaussian 0 Mθ⁻¹)
        (likelihoodPotential A b α)).map
        (fun θ ↦ WithLp.toLp 2 zTilde - Matrix.toEuclideanLin K θ) =
      ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 (updatedOptimalController J STilde L M_z zTilde zData yData ζ α))
        (K * posteriorCovariance Mθ A α * Kᵀ) := by
  intro Mθ A b K
  have hMθ : Mθ.PosDef := priorPrecision_posDef hL hMz zTilde hζ
  have hS : (posteriorCovariance Mθ A α).PosSemidef :=
    (posteriorCovariance_posDef hMθ hα A).posSemidef
  rw [gibbsPosterior_prior_eq_multivariateGaussian hMθ hα A b]
  have hfun : (fun θ : EuclideanSpace ℝ (ParamIdx ιm ιn) ↦
        WithLp.toLp 2 zTilde - Matrix.toEuclideanLin K θ) =
      fun θ ↦ Matrix.toEuclideanLin (-K) θ + WithLp.toLp 2 zTilde := by
    funext θ; rw [map_neg, LinearMap.neg_apply, sub_eq_neg_add]
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian _ hS (-K) (WithLp.toLp 2 zTilde)]
  congr 1
  · ext j
    rw [PiLp.add_apply, map_neg, LinearMap.neg_apply, PiLp.neg_apply, toEuclideanLin_ofLp,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    dsimp only [K]; rw [← Matrix.mulVec_mulVec, updatedOptimalController_apply, sub_eq_neg_add]
  · simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg]

end OptimalSolutionUpdateAndPushforward
end Papers.arxiv_2210_09044
end
