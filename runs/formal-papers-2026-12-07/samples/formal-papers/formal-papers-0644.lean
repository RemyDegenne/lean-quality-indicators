public section

namespace Papers.arxiv_2509_07474

open AdjointSensitivity Filter Matrix Set Topology

open ProbabilityTheory (kalmanFilterGain kalmanFilterGain_def)

open scoped Kronecker Matrix

section CentralFiniteDifferenceConsistency

theorem tendsto_centralDiffJacobian_kalmanCovStepResidual_prev
    {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    {PPrev : Matrix nx nx ℝ} (PCurr : Matrix nx nx ℝ)
    (hS : IsUnit (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)) :
    let PPred := F * PPrev * Fᵀ + Q
    let S := H * PPred * Hᵀ + R
    let K := kalmanStepGain F H Q R PPrev
    Tendsto (fun h : ℝ ↦ centralDiffJacobian (fun v ↦ (kalmanCovStepResidual F H Q R
      ((Matrix.vecLinearEquiv ℝ nx nx).symm v) PCurr).vec) h PPrev.vec) (𝓝[≠] 0)
      (𝓝 (((PPredᵀ * Hᵀ * (S⁻¹)ᵀ * H - 1) * F) ⊗ₖ ((1 - K * H) * F))) := by
  dsimp only
  let _ : NormedAddCommGroup (Matrix nx nx ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nx ℝ) := Matrix.normedSpace
  have hsymm : vecSymmCLM nx nx PPrev.vec = PPrev := Matrix.vecLinearEquiv_symm_vec PPrev
  have hf := (hasFDerivAt_matrix_vec
    (hasFDerivAt_kalmanCovStepResidual_prev F H Q R PCurr hS)).differentiableAt
  rw [← hsymm] at hf
  rw [← matrixCoordJac_kalmanCovStepResidual_prev F H Q R PCurr hS, matrixCoordJac_def]
  exact tendsto_centralDiffJacobian_coordJacobian
    (hf.comp PPrev.vec (vecSymmCLM nx nx).differentiableAt)

end CentralFiniteDifferenceConsistency
end Papers.arxiv_2509_07474
end
