public section

noncomputable section

namespace Papers.arxiv_2209_01102

open Bundle CovariantDerivative Real TauCeti.Manifold VectorField

open scoped ContDiff Manifold

section PointwiseRhs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

theorem rank_φ_add_one [FiniteDimensional ℝ E] (S : AlmostParacontactMetricStructure I M) (x : M) :
    Module.finrank ℝ (LinearMap.range (S.φ x)) + 1 = Module.finrank ℝ E := by
  have h := LinearMap.finrank_range_add_finrank_ker (S.φ x)
  rw [S.φ_def x, (S.toParacontact x).ker_φ,
    finrank_span_singleton (S.toParacontact x).ξ_ne_zero] at h
  exact h

end PointwiseRhs
end Papers.arxiv_2209_01102
end
end
