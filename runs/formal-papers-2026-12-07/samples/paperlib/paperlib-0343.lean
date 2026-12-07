public section

open scoped RealInnerProductSpace

namespace PaperLib.FractalCurveCalculus

section ElementaryScalar

theorem fDerivParam_cubic_div_three (α s : ℝ) :
    fDerivParam α (fun r : ℝ ↦ r ^ 3 / 3) s = (Real.Gamma (α + 1))⁻¹ * s ^ 2 := by
  have h : HasDerivAt (fun r : ℝ ↦ r ^ 3 / 3) (s ^ 2) s := by
    refine ((hasDerivAt_pow 3 s).div_const 3).congr_deriv ?_
    ring
  rw [fDerivParam_def, h.deriv, smul_eq_mul]

end ElementaryScalar
end PaperLib.FractalCurveCalculus
end
