public section

namespace ProbabilityTheory

open Filter MeasureTheory Set

open scoped ENNReal NNReal Topology

section SingleTermEstimatorAndGeometricPMF

variable {Ω : Type*}

@[simp, grind =]
lemma geometricLevelPMF_of_le {lStar l : ℕ} (rate : ℝ) (h : lStar ≤ l) :
    geometricLevelPMF lStar rate l =
      (1 - (2 : ℝ) ^ (-rate)) * ((2 : ℝ) ^ (-rate)) ^ (l - lStar) := by
  simp [geometricLevelPMF_def, h]

end SingleTermEstimatorAndGeometricPMF
end ProbabilityTheory
end
