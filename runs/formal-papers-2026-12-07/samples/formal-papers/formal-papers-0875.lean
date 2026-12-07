public section

namespace Papers.arxiv_2508_02432

open Equiv

section SwapAbsVal

theorem swapAbsVal_comm (ax ay : ℕ) (w : ℤ) :
    swapAbsVal ax ay w = swapAbsVal ay ax w := by
  by_cases hxy : ax = ay
  · subst hxy; rfl
  · by_cases hx : w.natAbs = ax
    · have hy : w.natAbs ≠ ay := fun h ↦ hxy (hx.symm.trans h)
      rw [swapAbsVal_def, swapAbsVal_def, ite_eq_left hx, ite_eq_right hy, ite_eq_left hx]
    · by_cases hy : w.natAbs = ay
      · rw [swapAbsVal_def, swapAbsVal_def, ite_eq_right hx, ite_eq_left hy, ite_eq_left hy]
      · rw [swapAbsVal_def, swapAbsVal_def, ite_eq_right hx, ite_eq_right hy, ite_eq_right hy,
          ite_eq_right hx]

end SwapAbsVal
end Papers.arxiv_2508_02432
end
