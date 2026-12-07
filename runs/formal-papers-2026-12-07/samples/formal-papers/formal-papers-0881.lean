@[expose] public section

namespace Papers.arxiv_2409_11371

open Bornology Filter MeasureTheory Metric Set Topology TopologicalSpace

open scoped BigOperators ComplexOrder Interval NNReal Real

section LeftHalfPlaneResolvent

theorem norm_cesaroSemigroupDen_ge {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    1 - (1 - Real.exp (-t)) * ‖z‖ ≤ ‖(((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1)‖ := by
  have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsub := norm_sub_norm_le (1 : ℂ) (-(((Real.exp (-t) - 1 : ℝ) : ℂ) * z))
  rw [norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith),
    neg_sub, sub_neg_eq_add, add_comm] at hsub
  exact hsub

end LeftHalfPlaneResolvent
end Papers.arxiv_2409_11371
end
