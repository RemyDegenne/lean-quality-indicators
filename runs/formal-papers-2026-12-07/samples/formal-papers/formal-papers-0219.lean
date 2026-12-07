@[expose] public section

noncomputable section

open scoped ContDiff Topology NNReal ENNReal

open Filter MeasureTheory Set Metric

namespace Papers.arxiv_2605_11641

theorem hasDerivAt_densitySource (x : ℝ) :
    HasDerivAt densitySource (x * (1 - 3 * x ^ 2) / (1 + x ^ 2) ^ 3) x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + 3 * t ^ 2) (6 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_add
      (((hasDerivAt_id x).fun_pow 2).const_mul 3)).congr_deriv (by simp; ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t ^ 2) ^ 2) (8 * x * (1 + x ^ 2)) x :=
    ((((hasDerivAt_const x 1).fun_add ((hasDerivAt_id x).fun_pow 2)).fun_pow 2).const_mul
      2).congr_deriv (by simp; ring)
  have hne : 2 * (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
  have hne1 : 1 + x ^ 2 ≠ 0 := by positivity
  exact (hd1.fun_div hd2 hne).congr_deriv (by field_simp [hne, hne1]; ring)

end Papers.arxiv_2605_11641
end
end
