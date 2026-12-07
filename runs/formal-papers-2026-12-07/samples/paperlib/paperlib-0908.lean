@[expose] public section

noncomputable section

open Finset

open scoped Nat PowerSeries

namespace Polynomial

section FiniteFreeAddConv

variable {R : Type*} [Field R] [CharZero R]

theorem finiteFreeCumulant_quadratic_witness :
    finiteFreeCumulant 2 (X ^ 2 - C (1 / 2 : ℚ)) 1 = 0 ∧
      finiteFreeCumulant 2 (X ^ 2 - C (1 / 2 : ℚ)) 2 = 1 := by
  have hp : (X ^ 2 - C (1 / 2 : ℚ)).Monic :=
    monic_X_pow_sub (by simp [degree_C])
  have hd : (X ^ 2 - C (1 / 2 : ℚ)).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp)]
    simp
  have ha1 : signedCoeff 2 (X ^ 2 - C (1 / 2 : ℚ)) 1 = 0 := by
    simp [signedCoeff_def, coeff_X_pow]
  have ha2 : signedCoeff 2 (X ^ 2 - C (1 / 2 : ℚ)) 2 = -(1 / 2 : ℚ) := by
    simp [signedCoeff_def, coeff_X_pow]
  constructor
  · rw [finiteFreeCumulant_one (by decide) hp hd, ha1]; norm_num
  · rw [finiteFreeCumulant_two (by decide) hp hd, ha1, ha2]; norm_num

end FiniteFreeAddConv
end Polynomial
end
end
