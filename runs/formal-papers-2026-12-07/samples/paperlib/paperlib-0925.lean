public section

open Filter Finset ProbabilityTheory

open scoped Topology

namespace PaperLib.Optimization.SimplexMixture

section MixtureProperties

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma mixtureHessian_comm (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) (j k : ι) :
    mixtureHessian K w p j k = mixtureHessian K w p k j := by
  simp only [mixtureHessian_apply, mul_comm (K _ j) (K _ k)]

end MixtureProperties
end PaperLib.Optimization.SimplexMixture
end
