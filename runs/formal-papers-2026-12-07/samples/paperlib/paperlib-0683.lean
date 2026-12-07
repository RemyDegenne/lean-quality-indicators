@[expose] public section

open Filter MeasureTheory Metric Module Set

open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Definitions

variable {E F F' : Type*} [PseudoMetricSpace E] [Zero E] [MeasurableSpace E]

section TopologicalCodomain

variable [TopologicalSpace F] [ENorm F] [TopologicalSpace F'] [ENorm F']

@[simp, grind =]
theorem eHomHerzMorreyNorm_exponent_top (μ : Measure E) (α lam : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eHomHerzMorreyNorm μ α lam p ∞ f =
      ⨆ k₀ : ℤ,
        ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) *
          eHomHerzMorreyTruncNorm μ α p ∞ k₀ f := by
  simp [eHomHerzMorreyNorm_def]

end TopologicalCodomain
end Definitions
end MeasureTheory
end
