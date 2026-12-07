public section

namespace Papers.arxiv_2506_15636

open QuantumInformation

open scoped Matrix InnerProductSpace

variable {n : ℕ}

variable {n : ℕ} {m_X m_Z : Type*}

section ReindexBridge

variable {m m_X m_Z ι ι' : Type*} [Fintype ι] [Fintype ι']

theorem cssCodeSpace_state_restoration_of_equiv [Finite m_X] [Finite m_Z] {n : ℕ} (e : ι ≃ Fin n)
    {H_X : Matrix m_X ι (ZMod 2)} {H_Z : Matrix m_Z ι (ZMod 2)} {x z x_hat z_hat : ι → ZMod 2}
    (hdeg : x + x_hat ∈ H_X.checkedBy.euclideanDual ∧ z + z_hat ∈ H_Z.checkedBy.euclideanDual)
    {ψ : QubitSpace n} (hψ : ψ ∈ cssCodeSpace (H_X.submatrix id e.symm) (H_Z.submatrix id e.symm))
    (k k_hat : ZMod 4) : ∃ k_res : ZMod 4,
      (pauliStringOp k_hat (x_hat ∘ e.symm) (z_hat ∘ e.symm)).adjoint
          (pauliStringOp k (x ∘ e.symm) (z ∘ e.symm) ψ) =
        ((Complex.I : ℂ) ^ k_res.val) • ψ ∧ ‖(Complex.I : ℂ) ^ k_res.val‖ = 1 :=
  cssCodeSpace_state_restoration
    ⟨(comp_symm_mem_euclideanDual_checkedBy_submatrix_iff e H_X (x + x_hat)).mpr hdeg.1,
      (comp_symm_mem_euclideanDual_checkedBy_submatrix_iff e H_Z (z + z_hat)).mpr hdeg.2⟩ hψ k k_hat

end ReindexBridge
end Papers.arxiv_2506_15636
end
