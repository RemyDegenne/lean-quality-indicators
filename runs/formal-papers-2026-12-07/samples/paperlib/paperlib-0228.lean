@[expose] public section

namespace Matrix

section SPermutationMatrices

section BlockDiag

variable {n : ℕ} {R : Type*}

section Factorization

variable [Semiring R]

variable [NeZero (1 : R)]

theorem isSPermMatrix_blockDiagProd_mul_mul {A : Matrix (Fin n × Fin n) (Fin n × Fin n) R}
    (hA : A.IsSPermMatrix) (γ δ : Fin n → Equiv.Perm (Fin n)) :
    (blockDiagProd (fun k ↦ (γ k).permMatrix R) * A *
      blockDiagProd (fun l ↦ (δ l).permMatrix R)).IsSPermMatrix := by
  rw [blockDiagProd_mul_eq_sPermOfTuple hA]; exact isSPermMatrix_sPermOfTuple R _ _

end Factorization
end BlockDiag
end SPermutationMatrices
end Matrix
end
