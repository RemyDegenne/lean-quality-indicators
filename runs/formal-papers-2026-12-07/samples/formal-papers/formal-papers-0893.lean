@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology

open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

section Dep

section

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

lemma uIZDep_nonneg (P : PMF (S × Y × Z)) : 0 ≤ uIZDep P :=
  le_min (cmiSZY_nonneg _) (cmiSZY_nonneg _)

end
end Dep
end Papers.arxiv_2204_10982
end
end
