public section

namespace Papers.arxiv_2212_11543

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability

open TauCeti (regularizedGamma_natCast regularizedGamma_eq_zero_of_nonpos_right
  complexToRealEuclidean inner_complexToRealEuclidean lintegral_fintype_prod_eq_prod)

open scoped ENNReal unitInterval Topology

section SampleSpaceMetrics

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω}

theorem integrable_log_sup_of_integrable_log {ι : Type*} [Fintype ι] [Nonempty ι]
    {Z : ι → Ω → ℝ} (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hZ_log : ∀ i, Integrable (fun ω ↦ Real.log (Z i ω)) P) :
    Integrable (fun ω ↦ Real.log (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Z i ω))) P :=
  integrable_of_mem_finset (Real.measurable_log.comp_aemeasurable <| by
    simp_rw [Finset.sup'_univ_eq_ciSup]; exact .iSup hZ_meas) hZ_log fun ω ↦
    let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' _ _; ⟨i, congrArg Real.log hi⟩

end SampleSpaceMetrics
end
end Papers.arxiv_2212_11543
end
