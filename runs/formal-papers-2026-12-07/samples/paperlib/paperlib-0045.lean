@[expose] public section

open Filter Function Metric Set TopologicalSpace

open scoped ENNReal NNReal Topology

namespace MeasureTheory

section LocallyDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

variable {μ : Measure X} {K K' : Set X}

theorem IsUnifLocDoublingMeasure.isLocallyDoublingOn (μ : Measure X)
    [IsUnifLocDoublingMeasure μ] (K : Set X) : IsLocallyDoublingOn μ K := by
  let C : ℝ≥0 := IsUnifLocDoublingMeasure.scalingConstantOf μ 4
  have hC_pos : (0 : ℝ) < (C : ℝ) := lt_of_lt_of_le zero_lt_one
    (by exact_mod_cast IsUnifLocDoublingMeasure.one_le_scalingConstantOf μ 4)
  let R : ℝ := IsUnifLocDoublingMeasure.scalingScaleOf μ 4
  have hR_pos : 0 < R := IsUnifLocDoublingMeasure.scalingScaleOf_pos μ 4
  refine ⟨(C : ℝ), hC_pos, fun x _ ↦ ⟨2 * R, by positivity, fun r hr hle ↦ ?_⟩⟩
  have hstep : μ (Metric.closedBall x (4 * (r / 2))) ≤
      (C : ℝ≥0∞) * μ (Metric.closedBall x (r / 2)) :=
    IsUnifLocDoublingMeasure.measure_mul_le_scalingConstantOf_mul μ ⟨by norm_num, le_rfl⟩
      (by linarith)
  rw [show (4 : ℝ) * (r / 2) = 2 * r by ring, ← ENNReal.ofReal_coe_nnreal] at hstep
  have hcb : μ (Metric.closedBall x (r / 2)) ≤ μ (Metric.ball x r) :=
    measure_mono (Metric.closedBall_subset_ball (by linarith))
  exact (measure_mono Metric.ball_subset_closedBall).trans <|
    hstep.trans (mul_le_mul_of_nonneg_left hcb zero_le)

end LocallyDoubling
end MeasureTheory
end
