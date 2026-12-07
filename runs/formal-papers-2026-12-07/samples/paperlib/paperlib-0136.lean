public section

open MeasureTheory Set Filter

open scoped ENNReal NNReal

namespace MeasureTheory.OptimalTransport.CouplingInterop

section MongeTransportBridge

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem transportCost_le_transportMapCost_of_hasLaw {μ : Measure X} {ν : Measure Y}
    {T : X → Y} (hT : ProbabilityTheory.HasLaw T ν μ) (c : X × Y → ℝ≥0∞) :
    TauCeti.transportCost c μ ν ≤ TauCeti.transportMapCost c μ T :=
  (TauCeti.transportCost_le_mongeCost c μ ν).trans (TauCeti.mongeCost_le_transportMapCost hT c)

end MongeTransportBridge
end MeasureTheory.OptimalTransport.CouplingInterop
end
