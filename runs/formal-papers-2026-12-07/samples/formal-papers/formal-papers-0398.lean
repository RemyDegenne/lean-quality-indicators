public section

namespace Papers.arxiv_2405_20912

open StochasticTravelModel

section AllPredResetREF

variable (P : TaskRoutingProblem) (M : StochasticTravelModel P) (dual : DualSolution P)

variable (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ) (L : PricingLabel P)

@[simp] theorem extendLabelDMPResetAllPred_qTime (j : Fin P.numTasks) :
    (extendLabelDMPResetAllPred P M dual q s L j).qTime =
      (M.stepTimingState q L.toTimingState j).qTime := by rfl

end AllPredResetREF
end Papers.arxiv_2405_20912
end
