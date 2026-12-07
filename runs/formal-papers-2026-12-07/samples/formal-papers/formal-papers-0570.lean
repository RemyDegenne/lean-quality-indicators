public section

noncomputable section

namespace Papers.arxiv_2210_03485

open Filter MeasureTheory ProbabilityTheory Set Topology

open scoped ENNReal Gradient InnerProduct InnerProductSpace

section DiscreteTrajectoryAndLagrangian

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

variable {Ω : Type*} [MeasurableSpace Ω] {N Nu d : ℕ}

lemma eulerMaruyamaTrapQoI_def (g : Euc(Nu) → Euc(d) → Euc(Nu)) (f : Euc(Nu) → ℝ) (T : ℝ) (N : ℕ)
    (σ : ℝ) (u0 : Euc(Nu)) (ξ : Fin N → Euc(Nu)) : eulerMaruyamaTrapQoI g f T N σ u0 ξ = fun z ↦
      let dt := T / (N : ℝ); let u := eulerMaruyamaState g σ dt u0 ξ z
      ∑ n : Fin N, ((f (u n.castSucc) + f (u n.succ)) / 2) * (dt / T) := by rfl

end DiscreteTrajectoryAndLagrangian
end Papers.arxiv_2210_03485
end
end
