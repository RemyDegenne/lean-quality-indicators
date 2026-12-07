public section

open MeasureTheory Set Filter Topology Matrix InnerProductSpace Laplacian TauCeti

open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section ModelAssumptions

theorem not_isNonnegIntegrableKernel_neg_one (d : ℕ) :
    ¬ IsNonnegIntegrableKernel (fun _ : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ)) :=
  fun h ↦ by linarith [h.2.1 0]

end ModelAssumptions
end ProbabilityTheory
end
