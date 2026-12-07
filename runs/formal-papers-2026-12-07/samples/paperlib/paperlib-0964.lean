@[expose] public section

open Set Filter

open scoped ContDiff ENNReal Set.Notation Topology

namespace PiTensorProduct

section SmoothLocusAndSubmanifolds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isLocallyClosed_image_continuousLinearEquiv (e : E ≃L[ℝ] F) {X : Set E}
    (hX : IsLocallyClosed X) : IsLocallyClosed (e '' X) := by
  have heq : e '' X = e.symm ⁻¹' X := e.image_eq_preimage_symm X
  rw [heq]
  exact hX.preimage e.symm.continuous

end SmoothLocusAndSubmanifolds
end PiTensorProduct
end
