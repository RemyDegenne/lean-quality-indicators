public section

open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace InformationTheory

section MultiSampleUpperBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {w : Ω → ℝ} {A : ℕ}

theorem integrable_iwaeSampleAvg (hw_int : Integrable w μ) :
    Integrable (iwaeSampleAvg w (A := A)) (Measure.pi fun _ : Fin A ↦ μ) := by
  rw [iwaeSampleAvg_def]
  exact (integrable_finsetSum Finset.univ fun a _ ↦
    (measurePreserving_eval (fun _ : Fin A ↦ μ) a).integrable_comp_of_integrable hw_int).div_const _

end MultiSampleUpperBound
end InformationTheory
end
