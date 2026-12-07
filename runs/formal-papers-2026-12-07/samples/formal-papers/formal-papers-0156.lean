public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set

open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

section Definitions

lemma ciSym_lower_le_upper (n : ℕ) (α : ℝ) (z : Fin n → RStar) :
    (ciSym n α).lower z ≤ (ciSym n α).upper z := by
  rw [ciSym_lower, ciSym_upper]
  exact QnPlus_le_QnMinus (qSym_pos n α) (half_le_qSym n α)

end Definitions
end Papers.arxiv_2609_28336
end
end
