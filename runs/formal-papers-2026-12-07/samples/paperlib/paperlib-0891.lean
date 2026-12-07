public section

noncomputable section

open Filter MeasureTheory Set

open scoped ContDiff Nat Topology

namespace Real

theorem confluentHypergeometric_half_three_halves_eq_integral (x : ℝ) :
    SpecialFunctions.confluentHypergeometric (1 / 2 : ℝ) (3 / 2 : ℝ) x =
      ∫ t in (0 : ℝ)..1, Real.exp (x * t ^ 2) := by
  have h := Complex.confluentHypergeometric_half_three_halves_eq_integral (x : ℂ)
  rw [← ofReal_confluentHypergeometric_half_three_halves x] at h
  have hint : ∫ t in (0 : ℝ)..1, Complex.exp ((x : ℂ) * (t : ℂ) ^ 2) =
      ((∫ t in (0 : ℝ)..1, Real.exp (x * t ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun t _ ↦ by push_cast; rfl
  rw [hint, Complex.ofReal_inj] at h; exact h

end Real
end
end
