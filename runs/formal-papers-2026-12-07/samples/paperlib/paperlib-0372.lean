public section

noncomputable section

open MeasureTheory Set Topology

open scoped ENNReal Topology BigOperators

namespace ProbabilityTheory

@[simp] theorem shiftPotentialPath_zero {N a K : ℕ} (h : a + K ≤ N) (y : BlockExt N a K → ℝ)
    (E₀ d₁ d₂ δ₁ : ℝ) (u : Fin K → ℝ) :
    shiftPotentialPath h y E₀ d₁ d₂ δ₁ u 0 = condBlockPotential h y u := by
  simp [shiftPotentialPath_def]

end ProbabilityTheory
end
end
