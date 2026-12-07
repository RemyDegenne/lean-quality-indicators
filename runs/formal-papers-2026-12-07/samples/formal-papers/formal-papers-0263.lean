public section

noncomputable section

namespace Papers.arxiv_2507_19023

open Filter MeasureTheory Set Topology

open scoped RealInnerProductSpace

section MollifierAndCanizo

theorem smoothKernelNd_tendsto_cocompact {n : ℕ} {η : ℝ} (hη : 0 < η) :
    Tendsto (smoothKernelNd n η) (cocompact (EuclideanSpace ℝ (Fin (n + 1)))) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro δ hδ
  refine Filter.mem_of_superset
    (isCompact_closedBall (0 : EN n) (1 / 2 + η)).compl_mem_cocompact fun x hx ↦ ?_
  rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  simpa [smoothKernelNd_eq_zero_of_le hη hx.le] using hδ

end MollifierAndCanizo
end Papers.arxiv_2507_19023
end
end
