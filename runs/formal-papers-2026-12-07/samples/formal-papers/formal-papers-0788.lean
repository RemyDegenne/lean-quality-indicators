public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal NNReal

namespace Papers.arxiv_2610_17736

section ClosedForms

theorem integral_sq_truncExpMeasure :
    ∫ x, x ^ 2 ∂truncExpMeasure =
      (1 / 72 - 85 / 72 * Real.exp (-12)) / (1 - Real.exp (-12)) := by
  rw [integral_truncExpMeasure_eq]; congr 1
  have hd (x : ℝ) : HasDerivAt (fun y ↦ -(y ^ 2 + y / 6 + 1 / 72) * Real.exp (-12 * y))
      (x ^ 2 * (12 * Real.exp (-12 * x))) x := by
    have hd1 : HasDerivAt (fun y ↦ -(y ^ 2 + y / 6 + 1 / 72)) (-(2 * x + 1 / 6)) x :=
      (((((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).div_const 6)).add_const (1 / 72)).neg
        ).congr_deriv (by simp only [id_eq]; ring)
    have hd2 : HasDerivAt (fun y ↦ Real.exp (-12 * y)) (-12 * Real.exp (-12 * x)) x := by
      simpa [id_eq, mul_comm] using ((hasDerivAt_id x).const_mul (-12)).exp
    exact (hd1.mul hd2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun x : ℝ ↦
      x ^ 2 * (12 * Real.exp (-12 * x))).intervalIntegrable 0 1)]
  norm_num; ring

end ClosedForms
end Papers.arxiv_2610_17736
end
