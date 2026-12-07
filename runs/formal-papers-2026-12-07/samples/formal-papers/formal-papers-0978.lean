open Filter Set Topology

open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace NNReal

public section

namespace Papers.arxiv_2410_17199

section FlowRegularityAndVariational

variable {d k : ℕ} (net : HopfieldNetwork d k)

theorem HopfieldNetwork.contDiff_invFlow_time (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 3 fun t ↦ net.invFlow t x₀ := by
  have hfun : (fun t ↦ net.invFlow t x₀) = fun t ↦ net.flow (-t) x₀ :=
    funext fun t ↦ net.invFlow_def t x₀
  rw [hfun]
  exact (net.contDiff_flow_time x₀).comp contDiff_neg

end FlowRegularityAndVariational
end Papers.arxiv_2410_17199
end
