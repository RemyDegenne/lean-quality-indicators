@[expose] public section

noncomputable section

open scoped Matrix Kronecker InnerProductSpace

namespace Papers.arxiv_2411_07538

section OperatorNorms

open scoped Matrix.Norms.L2Operator

theorem minRowSingularValue_eq_minSingularValue_of_le {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (A : Matrix p q ℝ) (h : Fintype.card p ≤ Fintype.card q) :
    minRowSingularValue A = minSingularValue A := by
  rw [minRowSingularValue_def, minSingularValue_def, Nat.min_eq_left h]

end OperatorNorms
end Papers.arxiv_2411_07538
end
end
