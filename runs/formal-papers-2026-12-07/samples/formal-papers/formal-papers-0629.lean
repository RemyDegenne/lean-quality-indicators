public section

noncomputable section

open Bornology Filter InnerProductSpace Metric Set Topology

open scoped Gradient

namespace Papers.arxiv_2511_16116

section BoundaryBarrierNormed

variable {E : Type*} [NormedAddCommGroup E]

theorem boundaryBarrier_def (α r₁ : ℝ) (y₀ x : E) :
    boundaryBarrier α r₁ y₀ x = ‖x - y₀‖ ^ α - r₁ ^ α := rfl

end BoundaryBarrierNormed
end Papers.arxiv_2511_16116
end
end
