@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace InformationTheory

section BadRegions

variable {Y : Type*} [MeasurableSpace Y]

lemma not_isProbIndistinguishable_top_smul_dirac (ε δ : ℝ) (y₀ : Y) (Q : Measure Y) :
    ¬ IsProbIndistinguishable ε δ ((⊤ : ℝ≥0∞) • Measure.dirac y₀) Q :=
  fun h ↦ not_isOneSidedProbIndistinguishable_top_smul_dirac ε δ y₀ Q h.oneSided_left

end BadRegions
end InformationTheory
end
