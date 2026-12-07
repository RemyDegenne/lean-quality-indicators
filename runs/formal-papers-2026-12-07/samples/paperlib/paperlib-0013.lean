public section

open Filter Function MeasureTheory Set

open scoped Topology Interval intervalIntegral

namespace PaperLib.ODE

open _root_.ODE

theorem periodicAverage_eq_average_Icc {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    periodicAverage T f = ⨍ t in Icc (0 : ℝ) T, f t := by
  rw [periodicAverage_def, setAverage_eq, Real.volume_real_Icc_of_le hT.le, sub_zero, smul_eq_mul,
    intervalIntegral.integral_of_le hT.le, integral_Icc_eq_integral_Ioc]

end PaperLib.ODE
end
