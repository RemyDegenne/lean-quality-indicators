public section

universe u

namespace Papers.arxiv_2406_04036

open CompatibleLie CompatibleLieAlgebra

open scoped CompatibleLie

theorem ncl4_21_isSkewIsomorphic_inv {K : Type u} [Field K] {α : K} (hα : α ≠ 0) :
    IsSkewIsomorphic K (ncl4_21 K α) (ncl4_21 K α⁻¹) :=
  have ha2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have ha3 : α ^ 3 ≠ 0 := pow_ne_zero 3 hα
  have ha4 : α ^ 4 ≠ 0 := pow_ne_zero 4 hα
  let e : ncl4_21 K α ≃ₗ[K] ncl4_21 K α⁻¹ :=
    { toFun := fun x ↦
        ⟨vec4 (x.val 0) (-(α ^ 3 * x.val 1)) (-(α ^ 2 * x.val 2))
          (-(α ^ 3 * x.val 2) + α ^ 4 * x.val 3)⟩
      invFun := fun y ↦
        ⟨vec4 (y.val 0) (-((α ^ 3)⁻¹ * y.val 1)) (-((α ^ 2)⁻¹ * y.val 2))
          (-((α ^ 3)⁻¹ * y.val 2) + (α ^ 4)⁻¹ * y.val 3)⟩
      left_inv := fun x ↦ by
        ext i; fin_cases i
        · simp
        · simp [inv_mul_cancel_left₀ ha3]
        · simp [inv_mul_cancel_left₀ ha2]
        · simp; field_simp [hα]; ring
      right_inv := fun y ↦ by
        ext i; fin_cases i
        · simp
        · simp [mul_inv_cancel_left₀ ha3]
        · simp [mul_inv_cancel_left₀ ha2]
        · simp; field_simp [hα]; ring
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }
  have he : ∀ v : ncl4_21 K α, (e v).val =
      vec4 (v.val 0) (-(α ^ 3 * v.val 1)) (-(α ^ 2 * v.val 2))
        (-(α ^ 3 * v.val 2) + α ^ 4 * v.val 3) :=
    fun _ ↦ rfl
  isSkewIsomorphic_of_equiv e
    (fun x y ↦ by
      ext i
      simp only [he, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param]
      · field_simp [hα]; ring
      · field_simp [hα]; ring)
    (fun x y ↦ by
      ext i
      simp only [he, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param] <;> ring)

end Papers.arxiv_2406_04036
end
