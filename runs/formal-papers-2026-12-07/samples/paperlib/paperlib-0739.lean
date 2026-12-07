public noncomputable section

open Bundle CovariantDerivative Filter Manifold Metric Set TauCeti TauCeti.Manifold Topology

open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace RiemannianGeometry

section CartanHadamard

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]

@[simp]
theorem cartanHadamardDiffeomorph_apply
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (v : TangentSpace I p) :
    cartanHadamardDiffeomorph hK p v = riemannianExp I M p v :=
  congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _) v

end CartanHadamard
end RiemannianGeometry
end
