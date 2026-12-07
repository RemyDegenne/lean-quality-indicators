public section

noncomputable section

open MeasureTheory Set

open scoped unitInterval

namespace ProbabilityTheory

theorem uniformThreeWeights_pos (i : Fin 3) : 0 < uniformThreeWeights i := by
  simp only [uniformThreeWeights_apply]
  norm_num

end ProbabilityTheory
end
end
