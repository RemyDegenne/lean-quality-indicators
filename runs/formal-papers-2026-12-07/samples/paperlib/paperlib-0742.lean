@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator

open Function Matrix TauCeti

namespace TauCeti.TemperleyLieb

scoped instance instFactIsSelfAdjointComplexOfReal (x : ℝ) : Fact (IsSelfAdjoint (x : ℂ)) :=
  ⟨Complex.conj_ofReal x⟩

section ProjectionFamily

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

theorem exists_isTLJProjectionFamily_and_not_isTLJProjectionFamily [Nontrivial A] :
    (∃ E : Fin (2 - 1) → A, IsTLJProjectionFamily 1 E) ∧
      ∃ F : Fin (3 - 1) → A, ¬ IsTLJProjectionFamily 2 F := by
  refine ⟨⟨fun _ ↦ 1, one_pos, fun _ ↦ ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint]⟩,
      fun _ _ hij ↦ by omega, fun _ _ hij ↦ by omega⟩, ⟨fun _ ↦ 1, fun h ↦ ?_⟩⟩
  have hadj := h.mul_adjacent (i := 0) (j := 1) (Or.inl rfl)
  simp only [mul_one, Algebra.smul_def] at hadj
  have hunit : IsUnit (1 - (2 : ℂ)⁻¹) := Ne.isUnit (sub_ne_zero.mpr (by norm_num))
  have hdiff : algebraMap ℂ A (1 - (2 : ℂ)⁻¹) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]; exact hadj
  exact zero_ne_one <| calc
    (0 : A) = algebraMap ℂ A (1 - (2 : ℂ)⁻¹) * algebraMap ℂ A (hunit.unit⁻¹ : ℂˣ) := by
      rw [hdiff, zero_mul]
    _ = 1 := by rw [← map_mul, IsUnit.mul_val_inv, map_one]

end ProjectionFamily
end TauCeti.TemperleyLieb
end
