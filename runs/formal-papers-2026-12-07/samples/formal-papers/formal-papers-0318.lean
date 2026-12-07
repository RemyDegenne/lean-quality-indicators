@[expose] public section

open BinaryTree MeasureTheory ProbabilityTheory

open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2608_24948

@[simp, grind =]
lemma shiftSeq_apply (ω : ℕ → Fin 2) (k : ℕ) : shiftSeq ω k = ω (k + 1) := rfl

end Papers.arxiv_2608_24948
end
