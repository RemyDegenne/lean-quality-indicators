@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

open scoped ENNReal NNReal RealInnerProductSpace

namespace Optimization

section LocalPL

variable {E : Type*} [SeminormedAddCommGroup E]

namespace IsPolyakLojasiewiczOn

theorem le_apply {μ fStar : ℝ} {S : Set E} {f : E → ℝ} {g : E → E}
    (h : IsPolyakLojasiewiczOn μ fStar S f g) {x : E} (hx : x ∈ S) : fStar ≤ f x := (h.2 x hx).1

end IsPolyakLojasiewiczOn
end LocalPL
end Optimization
end
end
