@[expose] public section

namespace KineticTransport

open Filter Function MeasureTheory Metric Set Topology

open scoped ContDiff

section Definitions

variable {P : Type*} [MeasureSpace P]

theorem nonlocalDrift_def (K : (P × ℝ) → (P × ℝ) → ℝ) (f : ℝ → P → ℝ → ℝ) :
    nonlocalDrift K f = fun t η r ↦ ∫ p : P × ℝ, K (η, r) p * f t p.1 p.2 := rfl

end Definitions
end KineticTransport
end
