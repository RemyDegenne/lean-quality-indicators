public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real

open scoped Topology ENNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2605_25278

section RotatedBridge

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}

theorem upcrossingDensity1_statKernel_eq (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_pos : 0 < r 0) (hq_pos : 0 < -deriv^[2] r 0) (u s : ℝ) :
    upcrossingDensity1 (statKernel r) u s =
      (2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) := by
  have hr10 : r10 (statKernel r) s s = 0 := by simp [deriv_r_zero hX]
  have hrss : 0 < statKernel r s s := by simpa using hr_pos
  have hr11 : 0 < r11 (statKernel r) s s := by simpa using hq_pos
  rw [upcrossingDensity1_eq_of_r10_eq_zero hr10 hrss hr11]
  simp [neg_div]

end RotatedBridge
end Papers.arxiv_2605_25278
end
end
