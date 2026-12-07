public section

open Filter MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal NNReal Topology

namespace InformationTheory

section Conjugate

theorem nonnegFenchelConjugate_le_iff {f : ℝ → ℝ} {u : ℝ} {a : EReal} :
    nonnegFenchelConjugate f u ≤ a ↔ ∀ t ≥ 0, ((t * u - f t : ℝ) : EReal) ≤ a := by
  rw [nonnegFenchelConjugate_apply, iSup_le_iff]
  exact ⟨fun h t ht ↦ h ⟨t, ht⟩, fun h ⟨t, ht⟩ ↦ h t ht⟩

end Conjugate
end InformationTheory
end
