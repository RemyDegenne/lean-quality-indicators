@[expose] public section

open Filter Finset MeasureTheory Real

open scoped BigOperators ContDiff NNReal Topology

namespace Papers.arxiv_2608_02861

section InversionAndLaplace

variable {d : ℕ}

@[simp] theorem SigFunctional.coe_smul (c : ℂ) (f : SigFunctional d) (γ : SmoothPath d)
    (s t : ℝ) : (c • f) γ s t = c * f γ s t := rfl

end InversionAndLaplace
end Papers.arxiv_2608_02861
end
