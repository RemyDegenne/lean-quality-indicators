public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set

open scoped Topology ENNReal RealInnerProductSpace

namespace Papers.arxiv_2606_16926

section Assumptions

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

@[simp, grind =]
theorem descendsInBanach_iff {L : B → ℝ} {gradExt : B → B} {α : ℝ} :
    DescendsInBanach L gradExt α ↔
      0 < α ∧ ∀ f : B, α * ‖gradExt f‖ ^ 2 ≤ fderiv ℝ L f (gradExt f) := by rfl

end Assumptions
end Papers.arxiv_2606_16926
end
end
