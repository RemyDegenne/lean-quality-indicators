public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology

open scoped BigOperators ContDiff InnerProductSpace Real RealInnerProductSpace

namespace Papers.arxiv_2404_15188

theorem gLam_pos_of_mem_sphere {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (cG : ℝ) {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hne : ξ ≠ e) (hneg : ξ ≠ -e) :
    0 < gLam e cG lam ξ := by
  rw [gLam_def]
  have h1 : 0 ≤ (1 - lam) * bumpG e cG ξ :=
    mul_nonneg (sub_nonneg.mpr hlam.2) (bumpG_nonneg e cG ξ)
  have h2 : 0 < lam * funcH e ξ :=
    mul_pos hlam.1 (funcH_pos_of_ne_poles he hξ hne hneg)
  linarith

end Papers.arxiv_2404_15188
end
end
