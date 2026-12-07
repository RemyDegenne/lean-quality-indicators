@[expose] public section

namespace Papers.arxiv_2409_09087

open Filter Topology

open scoped RealInnerProductSpace

section ScheduledAdamAndEarlyStopping

theorem scheduledAdamParams_def (cfg : Optimization.AdamParams) (γ : ℝ) (t : ℕ) :
    scheduledAdamParams cfg γ t = { cfg with lr := expScheduledLr cfg.lr γ t } := rfl

end ScheduledAdamAndEarlyStopping
end Papers.arxiv_2409_09087
end
