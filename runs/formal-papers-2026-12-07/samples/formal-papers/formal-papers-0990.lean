@[expose] public section

open Module Polynomial Matrix

namespace Papers.arxiv_2405_07558

section BlockAlgebra

variable {K : Type*} [Semiring K]

theorem mulVec_onesKronVec {n m : ℕ} (A : Matrix (Fin n × Fin m) (Fin n × Fin m) K)
    (α : Fin m → K) (i : Fin n) :
    agentState (A *ᵥ onesKronVec n α) i = rowBlockSum A i *ᵥ α := by
  rw [agentState_mulVec]
  simp only [agentState_onesKronVec, rowBlockSum_def, Matrix.sum_mulVec]

end BlockAlgebra
end Papers.arxiv_2405_07558
end
