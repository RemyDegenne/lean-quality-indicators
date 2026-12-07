public section

namespace Papers.arxiv_2506_16045

open MeasureTheory

open scoped ENNReal Matrix ComplexOrder

section MeasureBounds

variable {X : Type*} [MeasurableSpace X]

theorem alphaStarStar_pos {η : X → ℝ} {μ : Measure X} [NeZero μ] (hη : MemLp η ∞ μ)
    (hmin : 0 < etaMin η μ) : 0 < alphaStarStar η μ := by
  rw [alphaStarStar_def]; exact mul_pos lambdaPlus_pos (pow_pos (etaMax_pos hη hmin) 3)

end MeasureBounds
end Papers.arxiv_2506_16045
end
