public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti

open scoped InnerProductSpace LinearPMap ENNReal NNReal

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section ReducedResolvent

theorem re_inner_reducedResolvent_nonneg {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (e₀ Δ₀ : ℝ)
    (x : H) : 0 ≤ (⟪x, T.reducedResolvent hT e₀ Δ₀ x⟫_ℂ).re := by
  rw [← clm_inner_symm (isSelfAdjoint_reducedResolvent hT e₀ Δ₀) x x]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (reducedResolvent_nonneg hT e₀ Δ₀)).2 x

end ReducedResolvent
end LinearPMap
end
end
