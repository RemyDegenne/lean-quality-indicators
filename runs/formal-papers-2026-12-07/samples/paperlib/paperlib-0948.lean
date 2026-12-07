@[expose] public section

namespace HurwitzContFract

open Complex MeasureTheory Set

open scoped ENNReal

theorem distortionUpperConst_eq_pow : distortionUpperConst = (2 + Real.sqrt 2) ^ 4 := by
  rw [distortionUpperConst_def, ← inv_pow, inv_one_sub_inv_sqrt_two]

end HurwitzContFract
end
