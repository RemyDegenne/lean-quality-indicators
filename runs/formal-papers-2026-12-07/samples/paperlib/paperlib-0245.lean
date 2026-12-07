@[expose] public section

open Filter MeasureTheory Set

open scoped InnerProductSpace Topology

namespace Optimization

section ModulusAndSmoothness

variable {ℓ : ℝ → ℝ}

theorem IsSmoothnessModulus.continuousOn (h : IsSmoothnessModulus ℓ) : ContinuousOn ℓ (Ici 0) := h.1

end ModulusAndSmoothness
end Optimization
end
