public section

noncomputable section

open Filter MeasureTheory Set

open scoped ENNReal Topology

namespace Optimization

section PowerLinearGrowth

variable {κ E : Type*} [Fintype κ]

theorem hasFiniteMoment_one_of_mem_wassersteinAmbiguityBall_ge_one {Ξ : Type*}
    [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {S : Set Ξ} {ξHat : κ → Ξ} {w : κ → ℝ} (hw : IsWeightVec w)
    {ρ : ℝ} {Q : Measure Ξ}
    (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall p S (finiteProbMeasure ξHat w) ρ) :
    TauCeti.HasFiniteMoment 1 Q := by
  have := hQ.1; have := isProbabilityMeasure_finiteProbMeasure ξHat hw
  have hne : TauCeti.wassersteinEDist 1 Q (finiteProbMeasure ξHat w) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((TauCeti.wassersteinEDist_mono_exponent hp Q _).trans hQ.2.2)
  rw [TauCeti.wassersteinEDist_comm measurable_edist] at hne
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist (hw.hasFiniteMoment_finiteProbMeasure ξHat 1)).2 hne

end PowerLinearGrowth
end Optimization
end
end
