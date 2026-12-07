@[expose] public section

open Filter MeasureTheory Set

open scoped BigOperators Pointwise

namespace Complex

@[simp, grind =]
theorem simplexBetaIntegrand_zero (a : Fin 1 → ℂ) (t : Fin 0 → ℝ) :
    simplexBetaIntegrand a t = 1 := by
  simp [simplexBetaIntegrand]

end Complex
end
