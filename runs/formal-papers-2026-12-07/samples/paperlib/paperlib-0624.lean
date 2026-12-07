public section

noncomputable section

open Filter MeasureTheory Real Set

open scoped Topology

namespace ProbabilityTheory

variable {η lam x : ℝ}

theorem survivalFun_chenMeasure_of_nonneg (hη : 0 < η) (hlam : 0 < lam) {x : ℝ} (hx : 0 ≤ x) :
    survivalFun (chenMeasure η lam) x = Real.exp (η * (1 - Real.exp (x ^ lam))) := by
  rw [survivalFun_def, one_sub_cdf_chenMeasure hη hlam hx]

end ProbabilityTheory
end
end
