@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_06336

open Filter Metric Set

section ParameterStep

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder InnerProductSpace RealInnerProductSpace

theorem norm_forwardOp_sub_le {m n np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ} {C_H C_HH : ℝ}
    (hH : HasBoundedSecondDeriv H C_H C_HH) (p₁ p₂ : EuclideanSpace ℝ (Fin np)) :
    ‖H p₁ - H p₂‖ ≤ Real.sqrt np * C_H * ‖p₁ - p₂‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ ↦ (hH.1.differentiable (by norm_num)) p)
    (fun p _ ↦ norm_op_le_sqrt_card_mul (fderiv ℝ H p) hH.2.1.le (hH.2.2.2.1 p))
    (mem_univ p₂) (mem_univ p₁)

end ParameterStep
end Papers.arxiv_2605_06336
end
end
