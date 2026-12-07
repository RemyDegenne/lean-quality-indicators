public section

open Bundle Filter MeasureTheory Metric Set Topology

open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold

section LipschitzCausality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

section

variable {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

theorem LipCausalLe.refl (τ : TimeOrientation g) (x : X) : LipCausalLe τ x x := Or.inl rfl

end
end LipschitzCausality
end TauCeti.Manifold
end
end
