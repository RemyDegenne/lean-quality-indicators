public section

namespace Papers.arxiv_2410_04832

open Filter Metric Set

open scoped Topology ENNReal NNReal Pointwise

theorem singletonToRadstromL_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    singletonToRadstromL X =
      ClosedBoundedConvex.radstromToSphereL.comp
        (ClosedBoundedConvex.singletonRadstromLI (V := X)).toContinuousLinearMap := by rfl

end Papers.arxiv_2410_04832
end
