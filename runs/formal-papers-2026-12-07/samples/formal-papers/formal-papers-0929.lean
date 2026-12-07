@[expose] public section

open Filter Function MeasureTheory Set

namespace Papers.arxiv_2210_10404

open ODE Dynamics

section CosineRates

theorem rfmCosineRate_periodic (uBar A φ : ℝ) :
    Periodic (rfmCosineRate uBar A φ) 1 := by
  intro t
  simp only [rfmCosineRate_def, mul_add, mul_one, add_right_comm (2 * Real.pi * t) (2 * Real.pi) φ,
    Real.cos_add_two_pi]

end CosineRates
end Papers.arxiv_2210_10404
end
