@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal

namespace Papers.arxiv_2208_06016

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem ccCoverageProbFormula_def (R h θ w : ℝ) (l kHat : ℕ) :
    ccCoverageProbFormula R h θ w l kHat = coverageProbFormula R h θ w (l * kHat) :=
  rfl

end Papers.arxiv_2208_06016
end
end
