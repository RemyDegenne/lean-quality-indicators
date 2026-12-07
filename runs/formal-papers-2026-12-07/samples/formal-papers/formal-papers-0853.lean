@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

open scoped MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2403_18528

section BackwardRecursion

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

theorem continuous_dpValueCoeff [HasPosDefPostReturnCov P] (t : ℕ) :
    Continuous (Function.uncurry (P.dpValueCoeff t)) := (P.dpValueCoeff_properties t).1

end AttentionLQProblem
end BackwardRecursion
end Papers.arxiv_2403_18528
end
