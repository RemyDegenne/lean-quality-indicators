public section

open Filter Set TopologicalSpace Topology MeasureTheory

open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section MonotoneAC

theorem locallyAbsolutelyContinuousOn_realRestrict_of_lintegral_eq
    {G : ℝ → EReal} (hG : Monotone G) {U : TopologicalSpace.Opens ℝ}
    (hUG : U ≤ regularDomain G) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (U : Set ℝ)))
    (hrep : ∀ ⦃x y : ℝ⦄, x ∈ (U : Set ℝ) → y ∈ (U : Set ℝ) → x ≤ y →
      ENNReal.ofReal (realRestrict G y - realRestrict G x) = ∫⁻ t in Set.Ioc x y, g t) :
    LocallyAbsolutelyContinuousOn (realRestrict G) (U : Set ℝ) := by
  rw [locallyAbsolutelyContinuousOn_iff]; intro a b hab hsub
  have ha := hsub (left_mem_Icc.mpr hab); have hb := hsub (right_mem_Icc.mpr hab)
  let f₀ : ℝ → ℝ := fun t ↦ (g t).toReal
  have hg_ab := hg.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans hsub) le_rfl)
  have hint_on : IntegrableOn f₀ (Set.Ioc a b) volume := integrable_toReal_of_lintegral_ne_top hg_ab
    (by rw [← hrep ha hb hab]; exact ENNReal.ofReal_ne_top)
  have hint : IntervalIntegrable f₀ volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint_on
  have hAC_int :=
    (LipschitzWith.const (realRestrict G a)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  refine hAC_int.congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht; have htU := hsub ht
  have hIoc_at : Set.Ioc a t ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_right ht.2
  have hae_lt : ∀ᵐ s ∂(volume.restrict (Set.Ioc a t)), g s < ∞ :=
    ae_lt_top' (hg_ab.mono_measure (Measure.restrict_mono hIoc_at le_rfl))
      (by rw [← hrep ha htU ht.1]; exact ENNReal.ofReal_ne_top)
  have heq : ENNReal.ofReal (realRestrict G t - realRestrict G a) =
      ENNReal.ofReal (∫ s in a..t, f₀ s) := by
    rw [hrep ha htU ht.1, intervalIntegral.integral_of_le ht.1,
      ofReal_integral_eq_lintegral_ofReal (hint_on.mono_set hIoc_at)
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hae_lt.mono fun s hs ↦ (ENNReal.ofReal_toReal hs.ne).symm)
  have hdiff := (ENNReal.ofReal_eq_ofReal_iff
    (sub_nonneg.mpr (monotoneOn_realRestrict hG (hUG ha) (hUG htU) ht.1))
    (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ ENNReal.toReal_nonneg)).mp heq
  dsimp; linarith

end MonotoneAC
end PaperLib.MeasureTheory
end
