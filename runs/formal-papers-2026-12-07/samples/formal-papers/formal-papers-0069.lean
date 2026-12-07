@[expose] public section

namespace Papers.arxiv_2509_25571

open Filter Function Metric Set Topology ODE

section Kinematics

namespace IsClosedLoopPolarSolOn

variable {vLaw ωLaw : ℝ → ℝ → ℝ → ℝ} {ρ₀ δ₀ γ₀ T : ℝ} {ρ δ γ : ℝ → ℝ}

theorem hasDerivWithinAt_delta (h : IsClosedLoopPolarSolOn vLaw ωLaw ρ₀ δ₀ γ₀ T ρ δ γ) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt δ (vLaw (ρ t) (δ t) (γ t) / ρ t * Real.sin (γ t)) (Ico 0 T) t :=
  h.isPolarUnicycleSolOn.hasDerivWithinAt_delta ht

end IsClosedLoopPolarSolOn
end Kinematics
end Papers.arxiv_2509_25571
end
