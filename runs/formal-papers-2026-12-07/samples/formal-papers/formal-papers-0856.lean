@[expose] public section

noncomputable section

open Filter Set Topology

open scoped InnerProductSpace

namespace Papers.arxiv_2406_09772

section ContinuousFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isAGDFlow_iff_isVelocityHeavyBallFlow_sub (μ : ℝ) (gradf : E → E) (x y : ℝ → E) :
    IsAGDFlow μ gradf x y ↔ IsVelocityHeavyBallFlow 2 μ⁻¹ gradf x (fun t ↦ y t - x t) := by
  have hy : (fun t ↦ x t + (y t - x t)) = y := funext fun t ↦ add_sub_cancel (x t) (y t)
  conv_lhs => rw [← hy]
  exact isAGDFlow_iff_isVelocityHeavyBallFlow μ gradf x (fun t ↦ y t - x t)

end ContinuousFlows
end Papers.arxiv_2406_09772
end
end
