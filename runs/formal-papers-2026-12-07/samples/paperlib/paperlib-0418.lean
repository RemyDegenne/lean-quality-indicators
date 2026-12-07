public section

noncomputable section

open Filter MeasureTheory

open scoped Topology

namespace Matrix

section NormalizedFrobenius

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

theorem normalizedFrobeniusNorm_def (A : Matrix n n 𝕜) :
    normalizedFrobeniusNorm A =
      Real.sqrt ((Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) := by
  rfl

end NormalizedFrobenius
end Matrix
end
end
