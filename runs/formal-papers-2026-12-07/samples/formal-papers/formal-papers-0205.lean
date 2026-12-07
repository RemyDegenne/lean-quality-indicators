@[expose] public section

namespace Papers.arxiv_2401_03147

open scoped BigOperators Matrix

open PaperLib

section Sweeps

variable {M k : ℕ} {Q : Quad1D M}

namespace ForwardSweep1D

theorem rhs_eq_HPrefix_mulVec {G : Partition1D M k Q} (sw : ForwardSweep1D G)
    (psiL : Fin M → ℝ) (i : Fin (k + 1)) :
    sw.rhs psiL i = sw.HPrefix i *ᵥ psiL := by
  refine Fin.induction (motive := fun idx ↦ sw.rhs psiL idx = sw.HPrefix idx *ᵥ psiL) ?_ ?_ i
  · rw [rhs_zero, HPrefix_zero, Matrix.one_mulVec]
  · intro j ih
    rw [rhs_succ, ih, HPrefix_succ, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]

end ForwardSweep1D
end Sweeps
end Papers.arxiv_2401_03147
end
