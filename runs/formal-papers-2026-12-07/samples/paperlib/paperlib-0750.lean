public section

open MeasureTheory Filter Set

open scoped Topology ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

section EntropyDissipation

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

theorem coeFn_logRealLp
    {g : E → ℝ} (hg : MemLp (fun x ↦ Real.log (g x)) 2 μ) :
    (logRealLp μ g : E → ℝ) =ᵐ[μ] fun x ↦ Real.log (g x) := by
  rw [logRealLp, dite_eq_left_of_eq_true (eq_true hg)]; exact hg.coeFn_toLp

end EntropyDissipation
end ProbabilityTheory
end
