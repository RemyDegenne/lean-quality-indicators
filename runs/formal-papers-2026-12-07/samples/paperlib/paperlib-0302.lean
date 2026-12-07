public section

namespace PaperLib

section ComplexFrobeniusEulerKernel

open Complex Topology

open scoped NNReal ENNReal

theorem hasSum_frobeniusEuler_div_factorial_of_norm_lt_radius {u : ℂ} (hu : u ≠ 1) {z : ℂ}
    (hz : ‖z‖ < frobeniusEulerGenRadius u) :
    HasSum (fun n : ℕ ↦ frobeniusEuler u n * z ^ n / (n.factorial : ℂ))
      ((1 - u) / (Complex.exp z - u)) := by
  simpa only [Polynomial.eval_zero_frobeniusEuler, frobeniusEulerGenKernel_zero_left] using
    hasSum_eval_frobeniusEuler_div_factorial_of_norm_lt_radius hu 0 hz

end ComplexFrobeniusEulerKernel
end PaperLib
end
