public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability

open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.Statistics.DecisionTheory.MinimaxBayesAdmissible

universe u v w

attribute [instance] StatisticalDecisionProblem.isMarkov

section JamesStein

variable {ι : Type*} [Fintype ι]

theorem jamesSteinEstimatorShrink_def (c : ℝ) :
    jamesSteinEstimatorShrink c = fun y : EuclideanSpace ℝ ι ↦ (1 - c / ‖y‖ ^ 2) • y := by rfl

end JamesStein
end PaperLib.Statistics.DecisionTheory.MinimaxBayesAdmissible
end
