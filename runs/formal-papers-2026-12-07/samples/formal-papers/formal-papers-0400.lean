@[expose] public section

open scoped Nat

namespace Papers.arxiv_2602_07426

theorem mergeStep_def (r : ℕ) (σ : List ℕ) :
    mergeStep r σ = insertSorted (σ.take r).sum (σ.drop r) := rfl

end Papers.arxiv_2602_07426
end
