@[expose] public section

open scoped InnerProductSpace Matrix

namespace Matrix

section BlockSVDDefs

variable {m n r m₂ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [DecidableEq r]

variable {eRow : r ⊕ m₂ ≃ m} {eCol : r ⊕ n₂ ≃ n}
  {A : Matrix m n ℝ} {U : Matrix m m ℝ} {d : r → ℝ} {V : Matrix n n ℝ}

theorem IsBlockSVD.pos (h : IsBlockSVD eRow eCol A U d V) (i : r) : 0 < d i := h.2.2.1 i

end BlockSVDDefs
end Matrix
end
