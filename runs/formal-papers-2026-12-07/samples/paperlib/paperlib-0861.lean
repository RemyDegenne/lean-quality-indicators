public section

open MeasureTheory ProbabilityTheory

open scoped BigOperators NNReal Matrix

namespace PaperLib.ProbabilityTheory

section GOEMatrix

@[fun_prop]
theorem measurable_symmetrizedGaussianMatrix {n : ℕ} :
    Measurable (symmetrizedGaussianMatrix (n := n)) :=
  continuous_symmetrizedGaussianMatrix.measurable

end GOEMatrix
end PaperLib.ProbabilityTheory
end
