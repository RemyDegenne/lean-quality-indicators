@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Set

open scoped ENNReal Topology

section IncompleteBetaBasic

theorem incompleteBeta_eq_setIntegral_Ioo {x a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    incompleteBeta x a b = ∫ t in Ioo (0 : ℝ) x, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  rw [incompleteBeta_eq_intervalIntegral ha hb hx, intervalIntegral.integral_of_le hx.1,
    integral_Ioc_eq_integral_Ioo]

end IncompleteBetaBasic
end ProbabilityTheory
end
