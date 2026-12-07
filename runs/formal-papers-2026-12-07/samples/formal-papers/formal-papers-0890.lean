public section

open Filter Function MeasureTheory Set

open scoped ENNReal NNReal Topology MeasureTheory

namespace Papers.arxiv_2112_00349

section MetricApproximation

open MeasureTheory.SimpleFunc

variable {α : IntervalEndpoint} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [BanachFunctionSpace α E] [IsSymmetricSpace α E]

theorem integrableOn_toL0 (x : E) {A : Set α.Elem} (hAm : MeasurableSet A)
    (hAf : α.measure A < ⊤) : IntegrableOn (BanachFunctionSpace.toL0 x) A α.measure := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ α.measure A) with h0 | hpos
  · rw [IntegrableOn, Measure.restrict_eq_zero.mpr h0.symm]; exact integrable_zero_measure
  · refine ⟨(BanachFunctionSpace.toL0 x).aestronglyMeasurable.restrict, ?_⟩
    change ∫⁻ t in A, ‖BanachFunctionSpace.toL0 x t‖ₑ ∂α.measure < ⊤
    let f (t : α.Elem) : ℝ≥0∞ := ENNReal.ofReal |BanachFunctionSpace.toL0 x t|
    rw [show (∫⁻ t in A, ‖BanachFunctionSpace.toL0 x t‖ₑ ∂α.measure) = ∫⁻ t in A, f t ∂α.measure
      from lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal_abs _]
    have hf_meas : Measurable f := ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (BanachFunctionSpace.toL0 x).measurable)
    let sn (n : ℕ) : SimpleFunc α.Elem ℝ≥0∞ := SimpleFunc.eapprox f n
    let gn (n : ℕ) : SimpleFunc α.Elem ℝ := (sn n).map ENNReal.toReal
    have hsn_lt (n : ℕ) (t : α.Elem) : sn n t < ⊤ :=
      (eapprox_le hf_meas n t).trans_lt ENNReal.ofReal_lt_top
    have hgn_nonneg (n : ℕ) (t : α.Elem) : 0 ≤ gn n t := ENNReal.toReal_nonneg
    have hgn_le (n : ℕ) (t : α.Elem) : gn n t ≤ |BanachFunctionSpace.toL0 x t| :=
      ENNReal.toReal_ofReal (abs_nonneg _) ▸
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (eapprox_le hf_meas n t)
    have hnorm_pos : 0 < ‖indicatorElem α E A hAm hAf‖ := norm_indicatorElem_pos hAm hpos hAf
    have hAj_pos : 0 < α.measure.real A := ENNReal.toReal_pos hpos.ne' hAf.ne
    let bound : ℝ≥0∞ := ENNReal.ofReal (α.measure.real A * ‖x‖ / ‖indicatorElem α E A hAm hAf‖)
    have hlint_le (n : ℕ) : ∫⁻ t in A, sn n t ∂α.measure ≤ bound := by
      have hstep := norm_sum_simpleFunc_avg_le (ι := Unit) (A := fun _ ↦ A)
        (fun _ ↦ hAm) (fun _ ↦ hpos) (fun _ ↦ hAf) (fun _ _ hne ↦ (hne rfl).elim) x (gn n)
        fun t ↦ (abs_of_nonneg (hgn_nonneg n t)).trans_le (hgn_le n t)
      simp only [Fintype.univ_punit, Finset.sum_singleton, norm_smul, Real.norm_eq_abs] at hstep
      have hint_nonneg : 0 ≤ ∫ t in A, gn n t ∂α.measure := integral_nonneg (hgn_nonneg n)
      rw [abs_of_nonneg (by positivity)] at hstep
      have hint_bound : ∫ t in A, gn n t ∂α.measure ≤
          α.measure.real A * ‖x‖ / ‖indicatorElem α E A hAm hAf‖ := by
        rw [le_div_iff₀ hnorm_pos]
        exact (by field_simp [hAj_pos.ne'] : (∫ t in A, gn n t ∂α.measure) *
            ‖indicatorElem α E A hAm hAf‖ = α.measure.real A *
            ((α.measure.real A)⁻¹ * (∫ t in A, gn n t ∂α.measure) *
              ‖indicatorElem α E A hAm hAf‖)).trans_le (by gcongr)
      have : IsFiniteMeasure (α.measure.restrict A) := isFiniteMeasure_restrict.mpr hAf.ne
      rw [show ∫⁻ t in A, sn n t ∂α.measure = ENNReal.ofReal (∫ t in A, gn n t ∂α.measure) by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hgn_nonneg n))
          (gn n).aestronglyMeasurable, ENNReal.ofReal_toReal]
        · exact lintegral_congr fun t ↦ (ENNReal.ofReal_toReal (hsn_lt n t).ne).symm
        · refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr fun t ↦
            (Real.eNorm_of_nonneg (hgn_nonneg n t)).symm)
            ((gn n).integrable_of_isFiniteMeasure (μ := α.measure.restrict A)).hasFiniteIntegral)]
      exact ENNReal.ofReal_le_ofReal hint_bound
    rw [show ∫⁻ t in A, f t ∂α.measure = ⨆ n, ∫⁻ t in A, sn n t ∂α.measure by
      rw [← lintegral_iSup (fun n ↦ (sn n).measurable) (SimpleFunc.monotone_eapprox f)]
      exact lintegral_congr fun t ↦ (SimpleFunc.iSup_eapprox_apply hf_meas t).symm]
    exact (iSup_le hlint_le).trans_lt ENNReal.ofReal_lt_top

end MetricApproximation
end Papers.arxiv_2112_00349
end
