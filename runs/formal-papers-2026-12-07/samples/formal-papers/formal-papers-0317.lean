public section

noncomputable section

namespace Papers.arxiv_2509_14676

open Filter MeasureTheory Set Topology

open scoped QuantumHarmonic

section SchrodingerEquation

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}
  {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
  (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
  (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
  (γ : PontryaginDual G → ℝ) (hγ : IsBarronWeight γ)

theorem isSchrodingerSolution_schrodingerSolution
    {V : SpectralBarronSpace hm hirr hsq γ hγ 0}
    (hV : V ∈ barronOpenUnitBall hm hirr hsq γ hγ)
    (T : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    IsSchrodingerSolution hm hirr hsq γ hγ V T
      (schrodingerSolution hm hirr hsq γ hγ hV T) :=
  (schrodinger_existsUnique_solution hm hirr hsq γ hγ hV T).1.choose_spec.1

end SchrodingerEquation
end Papers.arxiv_2509_14676
end
end
