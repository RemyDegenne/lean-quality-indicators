public section

namespace PaperLib.Dynamics

open Complex Filter MeasureTheory Metric Set Topology

open scoped ENNReal

section CauchyParameterC1

theorem contDiffOn_cauchyIntegral_of_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set E} {K W : Set ℂ}
    (hU : IsOpen U) (hK_meas : MeasurableSet K) (hK_fin : volume K < ⊤)
    (hW : IsOpen W) (hWK : Disjoint W K)
    {hLp : E → Lp ℂ p (volume : Measure ℂ)}
    {L : E → (E →L[ℝ] Lp ℂ p (volume : Measure ℂ))}
    (hhLp_fderiv : ∀ t ∈ U, HasFDerivAt hLp (L t) t)
    (hL_cont : ContinuousOn L U) :
    ContDiffOn ℝ 1
      (fun q : E × ℂ ↦ ∫ z in K, (z - q.2)⁻¹ * (hLp q.1 : ℂ → ℂ) z) (U ×ˢ W) := by
  have hhLp_cont : ContinuousOn hLp U := fun t ht ↦
    (hhLp_fderiv t ht).continuousAt.continuousWithinAt
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro q hq
  refine ⟨U ×ˢ W, by
      rw [insert_eq_of_mem hq]
      exact mem_nhdsWithin_of_mem_nhds ((hU.prod hW).mem_nhds hq),
    fun h ↦ by simp at h,
    cauchyIntegralDF hK_meas hK_fin hLp L,
    fun x hx ↦ (hasFDerivAt_cauchyIntegral hK_meas hK_fin hW hWK hx.2
      (hhLp_fderiv x.1 hx.1)).hasFDerivWithinAt,
    contDiffOn_zero.mpr (continuousOn_cauchyIntegralDF hK_meas hK_fin hW hWK hhLp_cont hL_cont)⟩

end CauchyParameterC1
end PaperLib.Dynamics
end
