@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

open scoped Matrix MatrixOrder ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_10119

section MultivariateGiniDefs

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

theorem multivariateGiniOne_def (μ : Measure (EuclideanSpace ℝ ι)) :
    multivariateGiniOne μ =
      (∫ xy, ∑ i : ι,
          |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|
        ∂(μ.prod μ)) /
      (2 * ∑ i : ι,
        |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i|) := rfl

end MultivariateGiniDefs
end Papers.arxiv_2409_10119
end
