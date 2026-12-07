@[expose] public section

namespace Papers.arxiv_2204_00066

open scoped BigOperators

section Eq1Reconstruction

theorem reconstructConjugatePartsFromCorners_def (cs : List (ℕ × ℕ)) :
    reconstructConjugatePartsFromCorners cs = ∑ r : Fin cs.length, Multiset.replicate
      (if _ : r.1 + 1 < cs.length then cs[r].2 - cs[r.1 + 1].2 else cs[r].2 + 1)
      (cs[r].1 + 1) := rfl

end Eq1Reconstruction
end Papers.arxiv_2204_00066
end
