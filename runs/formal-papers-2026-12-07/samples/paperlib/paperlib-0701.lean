public section

noncomputable section

open Filter MeasureTheory Matrix Set

open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

namespace ProbabilityTheory

section SerdobolskiiResolvent

variable {Ω ι : Type*}

section MatrixOps

variable [Fintype ι] [DecidableEq ι]

variable [MeasurableSpace Ω]

@[simp] theorem serdobolskiiErrorMatrix_zero (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) (X : Fin n → Ω → EuclideanSpace ℝ ι) : serdobolskiiErrorMatrix P hn X 0 = 0 := by
  simp [serdobolskiiErrorMatrix]

end MatrixOps
end SerdobolskiiResolvent
end ProbabilityTheory
end
end
