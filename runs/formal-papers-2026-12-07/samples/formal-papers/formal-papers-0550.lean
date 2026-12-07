@[expose] public section

open Filter Function MeasureTheory Set

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2202_08191

section ContractionAndStability

theorem frechet_zero_basisComb_eq_mulVec {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {X : Fin n → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1)) (v : Fin n → ℝ) :
    (fun j ↦ schrodingerFrechetCLM 0 lam (X j)
      (basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) v)) =
      freeJacobian lam X φ *ᵥ v := by
  ext j
  rw [← frechetJacobian_zero_eq_freeJacobian hlam hX φ, basisComb_def, map_sum,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, frechetJacobian_apply,
    schrodingerFrechetCLM_apply 0 lam (hX j) (continuousOnToL2Unit (hφ l))]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_ae_unitIntervalMeasure_qn
    (continuousOnToL2Unit_ae_eq (hφ l)) (hX j)] with t ht hmem
  rw [ht hmem, frechetKernelFactor_apply]

end ContractionAndStability
end Papers.arxiv_2202_08191
end
