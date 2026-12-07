@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal Matrix NNReal unitInterval

namespace Papers.arxiv_2408_01825

theorem posY_def (c t : ℝ) (ω : MotionSampleSpace) :
    posY c t ω = c * ∫ s in (0 : ℝ)..t, (direction (directionAt s ω)).2 := rfl

end Papers.arxiv_2408_01825
end
end
