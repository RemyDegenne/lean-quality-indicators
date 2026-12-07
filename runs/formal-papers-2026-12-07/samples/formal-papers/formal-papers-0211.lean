public section

namespace Papers.arxiv_2610_04774

@[simp]
lemma val_sumEvenOddEquiv_inl (M : ℕ) (q : Fin M) :
    (sumEvenOddEquiv M (Sum.inl q) : ℕ) = 2 * (q : ℕ) := by
  rfl

end Papers.arxiv_2610_04774
end
