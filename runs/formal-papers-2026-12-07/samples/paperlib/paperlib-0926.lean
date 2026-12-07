public section

open Filter MeasureTheory ProbabilityTheory Set Topology

open scoped ENNReal NNReal

namespace PaperLib.Statistics

section ConfidenceDiameter

variable {Ω : Type*} [MeasurableSpace Ω] {M : Set (Measure Ω)}

theorem hasInfiniteDiameterPosProbAt_def (P : Measure Ω) (Γ : Partition M)
    (size : Set (Measure Ω) → ℝ) (R : Set (Measure Ω) → Set Ω) :
    HasInfiniteDiameterPosProbAt P Γ size R =
      (0 < P {ω : Ω | confidenceDiameter Γ size R ω = ⊤}) := by rfl

end ConfidenceDiameter
end PaperLib.Statistics
end
