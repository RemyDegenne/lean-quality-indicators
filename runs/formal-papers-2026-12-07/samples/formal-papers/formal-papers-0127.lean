public section

noncomputable section

open Filter Matrix Set Topology

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Pointwise

namespace Papers.arxiv_2609_06275

section ResolventCompactSetAndRadius

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem riccatiCovRadius_conj_units (A B : Matrix n n ℝ)
    (U : Matrix.GeneralLinearGroup n ℝ) :
    riccatiCovRadius ((U : Matrix n n ℝ) * A * (U⁻¹ : Matrix n n ℝ))
        ((U : Matrix n n ℝ) * B * (U⁻¹ : Matrix n n ℝ)) =
      riccatiCovRadius A B := by
  have hmul : ∀ X Y : Matrix n n ℝ,
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal :=
    fun X Y ↦ by ext i j; simp [Matrix.mul_apply]
  have h1 : (1 : Matrix n n ℝ).map Complex.ofReal = 1 :=
    Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one
  let Uc : (Matrix n n ℂ)ˣ :=
    { val := (U : Matrix n n ℝ).map Complex.ofReal, inv := (U⁻¹ : Matrix n n ℝ).map Complex.ofReal
      val_inv := by rw [← hmul, show (U : Matrix n n ℝ) * (U⁻¹ : Matrix n n ℝ) = 1 from by
        exact_mod_cast Units.mul_inv U, h1]
      inv_val := by rw [← hmul, show (U⁻¹ : Matrix n n ℝ) * (U : Matrix n n ℝ) = 1 from by
        exact_mod_cast Units.inv_mul U, h1] }
  rw [riccatiCovRadius_def, resolventCompactSet_conj_units]
  exact covRadius_image_conj_units Uc (resolventCompactSet A B)

end ResolventCompactSetAndRadius
end Papers.arxiv_2609_06275
end
end
