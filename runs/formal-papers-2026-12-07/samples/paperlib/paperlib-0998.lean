public section

noncomputable section

open Filter MeasureTheory Set Topology

open scoped ENNReal NNReal

namespace MeasureTheory.WassersteinCompact

open TauCeti (HasFiniteMoment IsCoupling IsGeodesicSegment IsGeodesicSpace WassersteinSpace
  wassersteinEDist)

open TauCeti.Probability (empiricalMeasureOfFintype)

section CompactWasserstein

section MetricCompactSimp

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

@[simp, grind =]
theorem homeomorphProbabilityMeasureOfCompact_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : WassersteinSpace p X) :
    homeomorphProbabilityMeasureOfCompact p X hp μ = (μ : ProbabilityMeasure X) :=
  let _ := compactSpace_wassersteinSpace (X := X) hp
  by rw [homeomorphProbabilityMeasureOfCompact_def, ← Homeomorph.coe_toEquiv,
    Continuous.toEquiv_homeoOfEquivCompactToT2, equivProbabilityMeasureOfCompact_apply]

end MetricCompactSimp
end CompactWasserstein
end MeasureTheory.WassersteinCompact
end
end
