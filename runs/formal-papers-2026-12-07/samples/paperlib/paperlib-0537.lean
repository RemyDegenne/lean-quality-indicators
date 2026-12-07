public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal Topology Function

namespace PaperLib.ProbabilityTheory

section DeterministicAllocation

section TrajectoryAPI

variable {K : ℕ} {R : Type*} [Zero R] [Add R] [SMul ℝ R]
  (hK : 0 < K) (B : ℕ) (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R)

@[simp, grind =]
theorem adaptiveArmSum_zero (j : Fin K) :
    adaptiveArmSum hK B score x 0 j = 0 := by
  rfl

end TrajectoryAPI
end DeterministicAllocation
end PaperLib.ProbabilityTheory
end
end
