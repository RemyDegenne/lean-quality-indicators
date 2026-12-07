@[expose] public section

open Filter MeasureTheory Set

open scoped ENNReal Topology

namespace Optimization.OptimalSearch

section TotalInvMarginal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}

theorem totalInvMarginal_def (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (lam : ℝ≥0∞) :
    totalInvMarginal μ s π d lam = ∫ x in s, invMarginalReturn s π d x lam ∂μ := rfl

end TotalInvMarginal
end Optimization.OptimalSearch
end
