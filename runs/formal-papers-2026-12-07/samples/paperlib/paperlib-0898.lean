@[expose] public section

open Bundle CovariantDerivative FiberBundle VectorField

open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

section BridgesAndReductions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

theorem IsRicciYamabeSoliton.isEinstein_of_isKillingField {V : Π x : M, TangentSpace I x}
    {lam alpha beta : ℝ} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (hK : IsKillingField I V) (halpha : alpha ≠ 0) :
    (CovariantDerivative.leviCivitaConnection I M).IsEinstein := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  rw [cov.isEinstein_iff]
  intro x
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ (TangentSpace I x)) with hn | hn
  · rw [cov.isEinsteinAt_iff]
    ext u v
    have hsub : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.mp hn
    rw [hsub.elim u 0]; simp
  · rw [cov.isEinsteinAt_iff_exists_ricciTensor_eq_smul x hn]
    exact ⟨(2 * lam - beta * cov.scalarCurvature x) / (2 * alpha),
      by ext u v; exact hsol.ricciTensor_eq_of_isKillingField hK halpha x u v⟩

end BridgesAndReductions
end TauCeti.Manifold
end
end
