@[expose] public section

open Matrix

namespace Papers.arxiv_2606_15181

section Examples

@[simp, grind =] lemma mixedExampleA_apply (i j : Fin 3) :
    mixedExampleA i j = Matrix.diagonal (![1, 2, 3] : Fin 3 → ℝ) i j := rfl

end Examples
end Papers.arxiv_2606_15181
end
