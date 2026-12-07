public section

namespace Papers.arxiv_2306_04050

namespace SequentialTokenizer

section HittingPrefixes

variable {S X : Type*} (tok : SequentialTokenizer S X)

lemma isHittingPrefix_iff (u : List S) :
    tok.IsHittingPrefix u ↔ u = [] ∨ (tok.emit u.dropLast).length < (tok.emit u).length := by
  rw [isHittingPrefix_def]

end HittingPrefixes
end SequentialTokenizer
end Papers.arxiv_2306_04050
end
