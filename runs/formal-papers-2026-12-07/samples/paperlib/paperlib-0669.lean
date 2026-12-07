@[expose] public section

noncomputable section

open Filter Set MeasureTheory

open scoped NNReal Topology

namespace Real

theorem integral_Ioi_one_mul_besselK_zero_sq_add_one_sq_pos :
    ∫ x in Ioi (1 : ℝ), x * (besselK 0 x ^ 2 + besselK 1 x ^ 2) =
      besselK 0 1 * besselK 1 1 ∧
      0 < ∫ x in Ioi (1 : ℝ), x * (besselK 0 x ^ 2 + besselK 1 x ^ 2) := by
  have heq : ∫ x in Ioi (1 : ℝ), x * (besselK 0 x ^ 2 + besselK 1 x ^ 2) =
      besselK 0 1 * besselK 1 1 := by
    simpa using integral_Ioi_mul_besselK_zero_sq_add_one_sq zero_lt_one
  exact ⟨heq, heq ▸ mul_pos (besselK_pos 0 zero_lt_one) (besselK_pos 1 zero_lt_one)⟩

end Real
end
end
