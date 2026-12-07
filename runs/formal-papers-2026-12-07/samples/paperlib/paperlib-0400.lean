public section

open Bundle CovariantDerivative Filter Function Manifold Module Set VectorField

open PaperLib.Geometry.Riemannian

open scoped Bundle ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti
  Topology

noncomputable section

namespace TauCeti.Manifold

section ExtrinsicFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {N : ℕ}

@[simp]
theorem foliatedFrameVec_mem (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (i : Fin N) (x : M) :
    foliatedFrameVec I D f i x ∈ D x := Submodule.starProjection_apply_mem _ _

end ExtrinsicFrame
end TauCeti.Manifold
end
end
