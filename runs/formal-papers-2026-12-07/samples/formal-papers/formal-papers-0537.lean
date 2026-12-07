public section

open Filter Function Matrix MeasureTheory Set

open scoped Topology

namespace Papers.arxiv_2505_01803

theorem lpVecNorm_nonneg {N : ℕ} (p : ℝ) (x : Fin N → ℝ) :
    0 ≤ lpVecNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) p) _

end Papers.arxiv_2505_01803
end
