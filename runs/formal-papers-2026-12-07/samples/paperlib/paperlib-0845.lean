public section

universe u v

open Polynomial

open scoped LaurentPolynomial

namespace Units

section Witnesses

theorem isIntegral_zmodFourShearUnit :
    IsIntegral (ZMod 4) (zmodFourShearUnit : Matrix (Fin 2) (Fin 2) (ZMod 4)) := by
  refine ⟨X ^ 2 - C 2 * X + 1, ?_, ?_⟩
  · rw [sub_eq_add_neg, add_assoc]
    refine monic_X_pow_add ?_
    refine (degree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨?_, ?_⟩)
    · rw [degree_neg]
      exact (degree_C_mul_X_le 2).trans_lt (by decide)
    · exact degree_one_le.trans_lt (by decide)
  · rw [← aeval_def, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_one]
    ext i j
    fin_cases i <;> fin_cases j <;> decide

end Witnesses
end Units
end
