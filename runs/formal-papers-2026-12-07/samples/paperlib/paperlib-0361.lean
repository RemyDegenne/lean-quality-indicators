@[expose] public section

noncomputable section

open MeasureTheory

open scoped Polynomial

namespace Quadrature

theorem sum_weights_chebyshevLegendreRule (M : ℕ) :
    ∑ p : Fin (2 * (M + 1)) × Fin (M + 1), (chebyshevLegendreRule M).weights p = 4 * Real.pi := by
  rw [Fintype.sum_prod_type]
  simp_rw [chebyshevLegendreRule_weights, ← Finset.mul_sum, sum_gaussLegendreWeights,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hM : ((M : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hM]
  ring

end Quadrature
end
end
