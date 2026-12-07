public section

namespace Papers.arxiv_2604_18541

open Filter MeasureTheory Set Topology

open scoped ContDiff RealInnerProductSpace SchwartzMap

noncomputable section

section Bisector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bisectorVec_def (u₁ u₂ : E) :
    bisectorVec u₁ u₂ = ‖u₁ + u₂‖⁻¹ • (u₁ + u₂) := rfl

end Bisector
end
end Papers.arxiv_2604_18541
end
