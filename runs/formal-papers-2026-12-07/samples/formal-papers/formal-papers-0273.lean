@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2406_11471

section TensorTET

variable {N k : ℕ} {I : Fin N → ℕ}

@[simp, grind =] theorem tetHankelMatrix_apply (Y : Tensor I) (X : ℕ → Tensor I) (n k : ℕ)
    (i j : Fin k) : tetHankelMatrix Y X n k i j = tensorInner Y (fwdDiff2 X (n + i.1 + j.1)) := rfl

end TensorTET
end Papers.arxiv_2406_11471
end
