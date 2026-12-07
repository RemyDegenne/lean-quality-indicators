public section

open MeasureTheory Set

namespace ProbabilityTheory

section MeasureAndMoments

theorem integral_cast_shiftedGeometricMeasure_half :
    ∫ k : ℕ, (k : ℝ) ∂shiftedGeometricMeasure ⟨1 / 2, by norm_num⟩ = 2 := by
  have hp : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 := fun h ↦ by
    have hval := congrArg Subtype.val h; norm_num at hval
  rw [integral_cast_shiftedGeometricMeasure hp]
  norm_num

end MeasureAndMoments
end ProbabilityTheory
end
