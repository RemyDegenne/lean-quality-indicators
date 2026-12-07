@[expose] public section

open Filter MeasureTheory Set

open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

section SubgaussianAndTailBounds

theorem measureReal_abs_orderedUStatistic_sub_integral_ge_le_unit
    {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (ι → α) → ℝ} (hh_meas : Measurable h)
    (hh : ∀ y, h y ∈ Set.Icc (0 : ℝ) 1)
    (hι : 0 < Fintype.card ι) (hικ : Fintype.card ι ≤ Fintype.card κ) {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi fun _ : κ ↦ μ).real
      {x | η ≤ |orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : ι ↦ μ)|} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2 / (Fintype.card ι : ℝ) ^ 2) := by
  simpa using measureReal_abs_orderedUStatistic_sub_integral_ge_le μ hh_meas zero_lt_one hh hι hικ
    hη

end SubgaussianAndTailBounds
end ProbabilityTheory
end
