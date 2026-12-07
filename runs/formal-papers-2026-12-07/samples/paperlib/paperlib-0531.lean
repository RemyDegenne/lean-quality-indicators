public section

open Bundle CovariantDerivative VectorField

open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

namespace ComplexAlmostContactMetricStructure

section TensorDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (S : ComplexAlmostContactMetricStructure I M)

theorem nijenhuisG_def (x : M) (w₁ w₂ : TangentSpace I x) :
    S.nijenhuisG x w₁ w₂ = S.covDerivG x (S.G x w₁) w₂ - S.covDerivG x (S.G x w₂) w₁ -
      S.G x (S.covDerivG x w₁ w₂) + S.G x (S.covDerivG x w₂ w₁) := rfl

end TensorDerivatives
end ComplexAlmostContactMetricStructure
end TauCeti.Manifold
end
end
