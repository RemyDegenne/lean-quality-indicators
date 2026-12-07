public section

open Filter Finset MeasureTheory Metric Set Topology

open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2410_18470

namespace BeaconConfig

variable {d n : ℕ} (cfg : BeaconConfig d n)

theorem doubleIntegratorConstantVelControl_def (k₁ k₂ : ℝ) :
    cfg.doubleIntegratorConstantVelControl k₁ k₂ = fun δ v vHat ↦
      (k₂ + 1) • cfg.gradControl δ - k₁ • (v - vHat) := rfl

end BeaconConfig
end Papers.arxiv_2410_18470
end
