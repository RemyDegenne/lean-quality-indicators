public section

namespace Papers.arxiv_2605_14321

lemma initialPatternWord_def (n : ℕ) :
    initialPatternWord n =
      wordA ++ wordPow (n - 1) wordB ++ wordC ++ wordD ++ wordPow (n - 2) wordE ++
        wordF ++ wordPow (n - 2) wordB ++ wordG := by rfl

end Papers.arxiv_2605_14321
end
