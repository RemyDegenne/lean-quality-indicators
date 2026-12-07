namespace Papers.arxiv_1110_1416

public section

section MatrixBlocks

variable {m n R : Type*}

@[simp]
theorem principalBlock_apply (M : Matrix m m R) {k : ℕ} (idx : Fin k → m)
    (r c : Fin k) :
    principalBlock M idx r c = M (idx r) (idx c) := by
  rfl

end MatrixBlocks
end
end Papers.arxiv_1110_1416
