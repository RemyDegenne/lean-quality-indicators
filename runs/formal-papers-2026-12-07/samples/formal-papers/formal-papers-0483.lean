public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set Topology

open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2603_26431

section LinearGaussianBase

variable {D ι ι_y : Type*} [Fintype D] [Fintype ι] [DecidableEq ι]
  [Fintype ι_y] [DecidableEq ι_y]

theorem lgObsMeasure_def (H : D → Matrix ι_y ι ℝ) (b : D → EuclideanSpace ℝ ι_y)
    (R : D → Matrix ι_y ι_y ℝ) (θ : EuclideanSpace ℝ ι) :
    lgObsMeasure H b R θ =
      Measure.pi fun d ↦ multivariateGaussian ((H d).toEuclideanLin θ + b d) (R d) := by
  rfl

end LinearGaussianBase
end Papers.arxiv_2603_26431
end
end
