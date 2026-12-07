public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set

open scoped Topology NNReal ENNReal

namespace PaperLib.ProbabilityTheory

section ChiSquaredSaddlepoint

theorem chisq_prefactor_one_eq_two_mul_gaussianPDFReal {b : ℝ} (hb : 0 < b) :
    2 * ((b ^ 2 / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 : ℝ)) * Real.exp (-b ^ 2 / 2) =
      2 * b * gaussianPDFReal 0 1 b := by
  rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg b),
    Real.sqrt_sq hb.le, TauCeti.Probability.gaussianPDFReal_zero_one,
    Real.sqrt_mul zero_le_two, show -(b ^ 2 / 2) = -b ^ 2 / 2 by ring]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hs2, hspi]

end ChiSquaredSaddlepoint
end PaperLib.ProbabilityTheory
end
end
