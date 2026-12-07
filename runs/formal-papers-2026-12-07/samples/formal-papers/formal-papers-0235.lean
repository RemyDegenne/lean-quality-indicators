@[expose] public section

open scoped BigOperators Matrix Kronecker

namespace Papers.arxiv_2103_17259

section KilmerMartinMap

theorem kilmerMartinMap_zero_zero_zero {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]
    (A : Tensor3 m n p) :
    kilmerMartinMap A 0 0 0 =
      (1 / (p : ℝ)) * ∑ l : Fin p, (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0 := by
  have : NeZero (min m n) := ⟨Nat.ne_of_gt (lt_min (NeZero.pos m) (NeZero.pos n))⟩
  have h := diagEntry_kilmerMartinMap A 0 0
  have hd : diagEntry (kilmerMartinMap A) (0 : Fin (min m n)) (0 : Fin p) =
      kilmerMartinMap A 0 0 0 := rfl
  rw [hd] at h; simpa using h

end KilmerMartinMap
end Papers.arxiv_2103_17259
end
