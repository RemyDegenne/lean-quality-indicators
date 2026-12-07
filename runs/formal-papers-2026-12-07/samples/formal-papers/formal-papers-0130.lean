public section

namespace Papers.arxiv_2401_15722

open MeasureTheory ProbabilityTheory

open scoped ENNReal

section RecoverySetsAndCounts

theorem alphaSubset_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (I : Set κ) (s : ℕ) :
    alphaSubset G I s = alphaSubspace G (Submodule.span F (stdBasisVec κ F '' I)) s := by
  rw [alphaSubset]

end RecoverySetsAndCounts
end Papers.arxiv_2401_15722
end
