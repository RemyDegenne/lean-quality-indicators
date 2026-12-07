public section

namespace Papers.arxiv_2501_09435

section Section6_1

theorem affine22_monic_poly_sols_iff (F : Polynomial ℤ) (hFm : F.Monic)
    (hFdeg : 0 < F.natDegree) (t : ℤ) :
    ((∃ x₁ x₂ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧
        Polynomial.eval (((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + 1) / ((x₁ : ℚ) * (x₂ : ℚ)))
          (F.map (algebraMap ℤ ℚ)) = ((F.eval t : ℤ) : ℚ)) ↔
      F.eval t = F.eval 3) ∧
    (∀ x₁ x₂ : ℕ, 0 < x₁ → 0 < x₂ →
      Polynomial.eval (((x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + 1) / ((x₁ : ℚ) * (x₂ : ℚ)))
        (F.map (algebraMap ℤ ℚ)) = ((F.eval t : ℤ) : ℚ) →
      IsAffine22Orbit (1, 1) (x₁, x₂)) := by
  refine ⟨⟨fun ⟨x₁, x₂, hx₁, hx₂, heq⟩ ↦ (affine22_sol_imp hFm hFdeg hx₁ hx₂ heq).1,
    fun ht ↦ ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩⟩,
    fun x₁ x₂ hx₁ hx₂ heq ↦ (affine22_solutions_from_one_one x₁ x₂ hx₁ hx₂).mp
      (affine22_sol_imp hFm hFdeg hx₁ hx₂ heq).2⟩
  have hq : (((1 : ℕ) : ℚ) ^ 2 + ((1 : ℕ) : ℚ) ^ 2 + 1) /
      (((1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ)) = ((3 : ℤ) : ℚ) := by norm_num
  rw [hq, eval_map_intCast F 3, ht]

end Section6_1
end Papers.arxiv_2501_09435
end
