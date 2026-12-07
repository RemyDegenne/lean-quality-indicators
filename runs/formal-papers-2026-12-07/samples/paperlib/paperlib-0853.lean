@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter

open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

section LogSumExp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiff_gaussianLogSumExp (β : ℝ) {A : Finset E} (hA : A.Nonempty) :
    ContDiff ℝ 1 (gaussianLogSumExp β A) :=
  contDiff_const.mul <| (ContDiff.sum fun t _ ↦
    (contDiff_const.mul (innerSL ℝ t).contDiff).exp).log fun _ ↦
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hA).ne'

end LogSumExp
end ProbabilityTheory
end
end
