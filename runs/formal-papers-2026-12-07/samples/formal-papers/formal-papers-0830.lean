public section

open MeasureTheory ProbabilityTheory InformationTheory

open scoped ENNReal

namespace Papers.arxiv_2209_01468

section RandomizedLaplace

variable {D : Type*}

theorem isProbabilityMeasure_randLaplaceMechanism (q : D → ℝ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hpos : ∀ᵐ u ∂ν, 0 < u) (d : D) :
    IsProbabilityMeasure (randLaplaceMechanism q ν d) := by
  refine ⟨?_⟩
  rw [randLaplaceMechanism_def,
    Measure.bind_apply MeasurableSet.univ (measurable_laplaceMeasure_inv (q d)).aemeasurable]
  have h1 : (fun u ↦ TauCeti.Probability.laplaceMeasure (q d) u⁻¹ Set.univ) =ᵐ[ν] fun _ ↦ 1 := by
    filter_upwards [hpos] with u hu
    have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (q d) u⁻¹) :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (inv_pos.mpr hu) (q d)
    exact measure_univ
  rw [lintegral_congr_ae h1, lintegral_one, measure_univ]

end RandomizedLaplace
end Papers.arxiv_2209_01468
end
