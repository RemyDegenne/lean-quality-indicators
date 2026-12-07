public section

noncomputable section

open Filter MeasureTheory Metric Set

open scoped NNReal Topology

namespace Papers.arxiv_2307_09599

@[simp]
theorem discontinuousAvgFunc_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E → ℝ) (F₁ F₂ : ℝ → E → E) (T : ℝ) (z : E) :
    discontinuousAvgFunc h F₁ F₂ T z =
      (1 / T) • ∫ t in (0 : ℝ)..T, piecewiseSwitchingFn h F₁ F₂ t z := rfl

end Papers.arxiv_2307_09599
end
end
