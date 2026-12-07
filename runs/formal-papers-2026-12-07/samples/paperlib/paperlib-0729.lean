public section

noncomputable section

namespace Metric

open Set

open scoped NNReal

section Envelopes

variable {X : Type*} [PseudoMetricSpace X] {κ α : ℝ≥0} {S : Set X} {u u₁ u₂ : X → ℝ} {M : ℝ}

theorem clippedHolderSupEnvelope_eq_of_mem (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : HolderOnWith κ α u S)
    {x : X} (hx : x ∈ S) (hM : |u x| ≤ M) : clippedHolderSupEnvelope M κ α S u x = u x := by
  rw [clippedHolderSupEnvelope_apply, holderSupEnvelope_eq_of_mem hα0 hα1 hu hx]
  obtain ⟨h1, h2⟩ := abs_le.mp hM; rw [min_eq_right h2, max_eq_right h1]

end Envelopes
end Metric
end
end
