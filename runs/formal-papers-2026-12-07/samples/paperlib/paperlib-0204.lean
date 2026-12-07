public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti TauCeti.Probability _root_.ProbabilityTheory

open scoped BigOperators ENNReal NNReal

namespace PaperLib.ProbabilityTheory

section AntiClustering

variable {Ω : Type*}

@[simp]
theorem garchForwardResid_one (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (ω : Ω) :
    garchForwardResid α₀ α₁ β₁ ξ 1 ω = α₀ := by
  simp [garchForwardResid_apply]

end AntiClustering
end PaperLib.ProbabilityTheory
end
end
