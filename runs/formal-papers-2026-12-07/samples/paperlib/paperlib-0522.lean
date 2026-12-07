public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Set
  TauCeti TauCeti.Manifold VectorField

open scoped Bundle ContDiff Manifold Topology

namespace Norden

section SmoothStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace AlmostComplexNordenStructure

variable (S : AlmostComplexNordenStructure I M)

theorem isConformalKahlerNorden_def :
    S.IsConformalKahlerNorden =
      (S.IsW1 ∧ S.leeFormThetaForm.IsClosed ∧ S.leeFormThetaStarForm.IsClosed) := by rfl

end AlmostComplexNordenStructure
end SmoothStructure
end Norden
end
end
