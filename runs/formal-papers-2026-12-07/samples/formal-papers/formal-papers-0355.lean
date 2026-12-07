public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set

open scoped NNReal Topology

namespace Papers.arxiv_2206_02062

section Proposition1

theorem spadGainClosed_ideal (ψ₁ ψ₂ κb κt Ts : ℝ) (Na : ℕ) :
    spadGainClosed ψ₁ ψ₂ κb κt Ts 0 Na = spadGainIdeal ψ₁ Ts κb κt := by
  rw [spadGainClosed_def, spadGainIdeal_def]; simp

end Proposition1
end Papers.arxiv_2206_02062
end
end
