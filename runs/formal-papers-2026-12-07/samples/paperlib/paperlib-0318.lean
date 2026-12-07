public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology

open scoped ContDiff ENNReal InnerProductSpace Laplacian NNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory.OptimalTransport.GradientFlowInterop

section WFRHellingerLimit

theorem wfrFunctional_diag_eq_hellingerSq {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace (N × N)] (δ : ℝ) (μ ν : Measure N)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MeasureTheory.wfrFunctional δ (μ.map fun x ↦ (x, x)) (ν.map fun x ↦ (x, x)) =
      4 * δ ^ 2 * InformationTheory.hellingerSq μ ν := by
  set diag : N → N × N := fun x ↦ (x, x)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  set γ₀ : Measure (N × N) := μ.map diag
  set γ₁ : Measure (N × N) := ν.map diag
  set σ : Measure N := μ + ν
  set Γ : Measure (N × N) := γ₀ + γ₁
  have : IsFiniteMeasure γ₀ := Measure.isFiniteMeasure_map μ diag
  have : IsFiniteMeasure γ₁ := Measure.isFiniteMeasure_map ν diag
  have hΓ : Γ = σ.map diag := (Measure.map_add μ ν hdiag).symm
  rw [MeasureTheory.wfrFunctional_eq_integral_wfrIntegrand]
  congr 1
  have hker_ae : ∀ᵐ z ∂Γ, MeasureTheory.wfrKernel δ z.1 z.2 = 1 := by
    have hsub : {z : N × N | MeasureTheory.wfrKernel δ z.1 z.2 ≠ 1} =
        (fun z : N × N ↦ MeasureTheory.wfrKernel δ z.1 z.2) ⁻¹' ({1}ᶜ) := by rfl
    rw [ae_iff, hsub, hΓ, Measure.map_apply hdiag
      ((measurableSet_singleton 1).compl.preimage (MeasureTheory.measurable_wfrKernel δ))]
    have hemp : diag ⁻¹' ((fun z : N × N ↦ MeasureTheory.wfrKernel δ z.1 z.2) ⁻¹' ({1}ᶜ)) = ∅ := by
      ext x; simp [diag]
    rw [hemp, measure_empty]
  obtain ⟨hrn₀, hrn₁⟩ := rnDeriv_map_diag_ae μ ν
  have hint_ae : MeasureTheory.wfrIntegrand δ γ₀ γ₁ Γ =ᵐ[Γ]
      fun z ↦ (Real.sqrt (μ.rnDeriv σ z.1).toReal - Real.sqrt (ν.rnDeriv σ z.1).toReal) ^ 2 := by
    filter_upwards [hrn₀, hrn₁, hker_ae] with z hz₀ hz₁ hker
    rw [MeasureTheory.wfrIntegrand_def, hz₀, hz₁, hker, mul_one]
    have h1 := Real.sq_sqrt (ENNReal.toReal_nonneg (a := μ.rnDeriv σ z.1))
    have h2 := Real.sq_sqrt (ENNReal.toReal_nonneg (a := ν.rnDeriv σ z.1))
    linarith [show (Real.sqrt (μ.rnDeriv σ z.1).toReal - Real.sqrt (ν.rnDeriv σ z.1).toReal) ^ 2 =
      Real.sqrt (μ.rnDeriv σ z.1).toReal ^ 2 + Real.sqrt (ν.rnDeriv σ z.1).toReal ^ 2 -
        2 * Real.sqrt (μ.rnDeriv σ z.1).toReal * Real.sqrt (ν.rnDeriv σ z.1).toReal by ring]
  have hf_meas : Measurable
      (fun z : N × N ↦
        (Real.sqrt (μ.rnDeriv σ z.1).toReal - Real.sqrt (ν.rnDeriv σ z.1).toReal) ^ 2) :=
    (((Measure.measurable_rnDeriv μ σ).ennreal_toReal.sqrt.sub
      (Measure.measurable_rnDeriv ν σ).ennreal_toReal.sqrt).pow_const 2).comp measurable_fst
  rw [integral_congr_ae hint_ae, hΓ, integral_map hdiag.aemeasurable hf_meas.aestronglyMeasurable]
  exact (InformationTheory.hellingerSq_def μ ν).symm

end WFRHellingerLimit
end PaperLib.MeasureTheory.OptimalTransport.GradientFlowInterop
end
end
