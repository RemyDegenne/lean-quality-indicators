public section

noncomputable section

namespace Papers.arxiv_2604_09949

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology

open scoped ENNReal Gradient RealInnerProductSpace

section ResponseVelocityDivergences

theorem divMu5_responseVel {m : ℝ} {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ p) (hr : p.1 ≠ 0) :
    divMu5 (responseVelR Φ) (responseVelZ m Φ) p = (m - 4) * partialZ Φ p := by
  rw [divMu5, partialR_responseVelR hΦ, partialZ_responseVelZ hΦ, responseVelR]
  field_simp [hr]
  ring

end ResponseVelocityDivergences
end Papers.arxiv_2604_09949
end
end
