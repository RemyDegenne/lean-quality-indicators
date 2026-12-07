public section

namespace Papers.arxiv_2607_01203

open scoped Matrix

section RightInverseAndBlockAlgebra

theorem blockDiagonal'_inv_of_isUnit {o : Type*} [Fintype o] [DecidableEq o]
    {α : o → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (D : ∀ i, Matrix (α i) (α i) ℝ) (hD : ∀ i, IsUnit (D i)) :
    IsUnit (Matrix.blockDiagonal' D) ∧
      (Matrix.blockDiagonal' D)⁻¹ = Matrix.blockDiagonal' (fun i ↦ (D i)⁻¹) := by
  have hmul : Matrix.blockDiagonal' D * Matrix.blockDiagonal' (fun i ↦ (D i)⁻¹) = 1 := by
    rw [← Matrix.blockDiagonal'_mul, show (fun i ↦ D i * (D i)⁻¹) = (1 : ∀ i, Matrix (α i) (α i) ℝ)
      from funext fun i ↦ Matrix.mul_nonsing_inv (D i) ((Matrix.isUnit_iff_isUnit_det _).mp (hD i)),
      Matrix.blockDiagonal'_one]
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ (by
      rw [← Matrix.det_mul, hmul, Matrix.det_one])), Matrix.inv_eq_right_inv hmul⟩

end RightInverseAndBlockAlgebra
end Papers.arxiv_2607_01203
end
