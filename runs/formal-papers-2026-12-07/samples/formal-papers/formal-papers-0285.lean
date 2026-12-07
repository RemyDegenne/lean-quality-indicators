@[expose] public section

namespace Papers.arxiv_2407_05675

open Filter MeasureTheory Polynomial

open scoped Matrix Topology

section SteadyStateStability

section SteadyStateDefs

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

theorem kalmanSteadyStateCov_eq_loewnerLim_riccatiIter (Ad : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qd : Matrix n n ℝ) (M : Matrix p p ℝ) :
    kalmanSteadyStateCov Ad C Qd M = Matrix.loewnerLim (Matrix.riccatiIter Adᵀ Cᵀ Qd M 0) := by
  rw [kalmanSteadyStateCov_def]
  exact congr_arg Matrix.loewnerLim (funext (kalmanPredCov_eq_riccatiIter_transpose Ad C Qd M 0))

end SteadyStateDefs
end SteadyStateStability
end Papers.arxiv_2407_05675
end
