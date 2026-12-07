public section

namespace PaperLib.RankMetric

section GrassmannianRecursions

variable {F L : Type*} [Field F] [Field L] [Fintype L]
  [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

variable [Fintype F]

lemma norm_sq_deltaSumTop_eq_of_comp_eq_one {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {r : ℕ} (hr₂ : 2 ≤ r) (hr : r < Module.finrank F L)
    {χ : (Lˣ ⧸ baseUnitsSubgroup F L) →* ℂˣ} (hχ : χ ≠ 1)
    (hχr : χ.comp (quotTruncNorm F σ r) = 1) :
    (Fintype.card F : ℝ) ^ Module.finrank F L *
        ((qBinom (Fintype.card F) r 1 : ℕ) : ℝ) ^ 2 * ‖deltaSumTop F σ hσ r χ‖ ^ 2 =
      (Fintype.card F : ℝ) ^ (2 * (Module.finrank F L - r + 1)) *
        ((qBinom (Fintype.card F) (Module.finrank F L) 1 : ℕ) : ℝ) ^ 2 *
        ‖deltaSumHyp F σ hσ (r - 2) (dualTwistChar σ (r - 1) χ)‖ ^ 2 := by
  have hid := congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2) (deltaSumTop_recursion hσ hr₂ hr hχ hχr)
  have hχ_inv : χ⁻¹ ≠ 1 := monoidHom_inv_ne_one hχ
  simp only [norm_mul, mul_pow, Complex.norm_pow, Complex.norm_natCast,
    norm_sq_gaussSum_liftQuotMulChar hχ_inv] at hid
  rw [← pow_mul, mul_comm (Module.finrank F L - r + 1) 2] at hid
  exact hid

end GrassmannianRecursions
end PaperLib.RankMetric
end
