public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set Topology

open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

section CovFormAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

theorem covFormNorm_metricProdCov (p : ℕ) {x : M} (T : CovForm I M p x) :
    covFormNorm I M (p + 2) (metricProdCov I M p T) =
      Real.sqrt (finrank ℝ E : ℝ) * covFormNorm I M p T := by
  rw [covFormNorm_def, covFormNorm_def, covFormNormSq_metricProdCov,
    Real.sqrt_mul (Nat.cast_nonneg _)]

end CovFormAlgebra
end TauCeti.Manifold
end
