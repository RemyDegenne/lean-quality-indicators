public section

open MeasureTheory NormedSpace

open scoped Matrix

namespace Papers.arxiv_2407_18769

section Prop2Definitions

variable {ιx ιu ιz : Type*}

lemma tdGammam_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    tdGammam Ac V B1c B2c μ t =
      tdE1 (ιx ⊕ ιu) * tdHm Ac V B1c B2c μ t * tdE2 (ιx ⊕ ιu) := by rfl

end Prop2Definitions
end Papers.arxiv_2407_18769
end
