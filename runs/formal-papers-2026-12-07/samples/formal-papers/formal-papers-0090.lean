public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2110_08078

section ChannelsAndCorollaries

lemma bitPhaseFlipSerialEACapacity_def (p q : ℝ) :
    bitPhaseFlipSerialEACapacity p q =
      2 + ((1 - p) * (1 - q)) * Real.logb 2 ((1 - p) * (1 - q)) +
        (p * (1 - q)) * Real.logb 2 (p * (1 - q)) +
        ((1 - p) * q) * Real.logb 2 ((1 - p) * q) +
        (p * q) * Real.logb 2 (p * q) := by rfl

end ChannelsAndCorollaries
end Papers.arxiv_2110_08078
end
end
