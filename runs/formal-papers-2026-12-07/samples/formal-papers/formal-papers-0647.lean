public section

noncomputable section

open MeasureTheory Set

open scoped ENNReal NNReal Topology Matrix InnerProductSpace

namespace Papers.arxiv_2505_21546

theorem patchWeight_eq_zero_on_frontier {U : Set (EuclideanSpace ℝ (Fin 2))}
    {h δ₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier U) :
    patchWeight U h δ₁ x = 0 := by
  rw [patchWeight_of_mem_closure hx.1, Metric.infDist_zero_of_mem hx]
  simp

end Papers.arxiv_2505_21546
end
end
