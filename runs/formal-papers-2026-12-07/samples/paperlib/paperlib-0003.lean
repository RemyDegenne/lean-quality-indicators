@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Set

open scoped ContDiff Nat Topology

namespace TauCeti.Real

theorem erfc_div_two_eq_gaussianQ (x : ℝ) :
    erfc x / 2 = ProbabilityTheory.gaussianQ (Real.sqrt 2 * x) := by
  rw [erfc_eq_two_mul_gaussianQ, mul_div_cancel_left₀ _ two_ne_zero]

end TauCeti.Real
end
end
