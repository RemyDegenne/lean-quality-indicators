@[expose] public section

open Bundle Filter MeasureTheory Set

open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace TauCeti.Nil

section VerticalGeodesicsAndNonUniqueness

@[simp] lemma verticalSpiral_apply_zero (x₀ y₀ z₁ z₂ θ : ℝ) :
    verticalSpiral x₀ y₀ z₁ z₂ θ 0 = toSubRiemannian (mk x₀ y₀ z₁) := by simp [verticalSpiral]

end VerticalGeodesicsAndNonUniqueness
end TauCeti.Nil
end
end
