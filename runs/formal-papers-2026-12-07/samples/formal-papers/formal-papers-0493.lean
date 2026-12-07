public section

namespace Papers.arxiv_2111_15062

open Filter MeasureTheory Set

section ShuffleHoffmanWrappers

@[simp, grind =]
lemma val_shuffleHoffmanZeroOfIndex (k : List ℕ) (hk : ∀ c ∈ k, 1 ≤ c)
    (hlast : ∀ hne : k ≠ [], 2 ≤ k.getLast hne) :
    (shuffleHoffmanZeroOfIndex k hk hlast).val =
      MonoidAlgebra.single (MultipleZeta.hoffmanWordOfIndex k) 1 := by rfl

end ShuffleHoffmanWrappers
end Papers.arxiv_2111_15062
end
