public section

noncomputable section

namespace Papers.arxiv_2403_04944.HugelschafferCurve

open MeasureTheory Real Set intervalIntegral

open scoped Real Interval

theorem volume_real_eggRegion {a b w q : ℝ}
    (hb : 0 < b) (hw : 0 < w) (hq : 0 < q) (hqwa : q ^ 2 * w < a) :
    MeasureTheory.volume.real (eggRegion a b w q) = eggAreaIntegral a b w q := by
  have hqw_pos : 0 < q ^ 2 * w := mul_pos (sq_pos_of_pos hq) hw
  have ha : 0 < a := hqw_pos.trans hqwa
  let D : ℝ → ℝ := fun x ↦ a ^ 2 + q ^ 4 * w ^ 2 + 2 * q ^ 2 * w * x
  let Y : ℝ → ℝ := fun x ↦ q * b * √(a ^ 2 - x ^ 2) / √(D x)
  have hD_pos : ∀ x ∈ Icc (-a) a, 0 < D x := fun x hx ↦ by
    dsimp only [D]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hqwa), hx.1]
  have hY_nonneg : ∀ x ∈ Icc (-a) a, 0 ≤ Y x := fun x _ ↦ by dsimp only [Y]; positivity
  have hslice : ∀ x ∈ Icc (-a) a,
      Prod.mk x ⁻¹' eggRegion a b w q = Icc (-Y x) (Y x) := fun x hx ↦ by
    ext y
    simp only [mem_preimage, mem_eggRegion, mem_Icc]
    have hDx : 0 < D x := hD_pos x hx
    have hYx0 : 0 ≤ Y x := hY_nonneg x hx
    have hYsq : (Y x) ^ 2 = q ^ 2 * b ^ 2 * (a ^ 2 - x ^ 2) / D x := by
      dsimp only [Y]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hx.1, hx.2]), Real.sq_sqrt hDx.le]
    have hpoly : unifiedCubicPoly a b w q (x, y) =
        D x * y ^ 2 - q ^ 2 * b ^ 2 * (a ^ 2 - x ^ 2) := by
      rw [unifiedCubicPoly_def]; dsimp only [D]; ring
    rw [hpoly]
    constructor
    · rintro ⟨-, hle⟩
      have hy2 : y ^ 2 ≤ (Y x) ^ 2 := by rw [hYsq, le_div_iff₀ hDx]; linarith
      exact abs_le.mp (by simpa [abs_of_nonneg hYx0] using sq_le_sq.mp hy2)
    · rintro ⟨hy1, hy2⟩
      refine ⟨hx, ?_⟩
      have habs : |y| ≤ Y x := abs_le.mpr ⟨hy1, hy2⟩
      have hy2' : y ^ 2 ≤ (Y x) ^ 2 := by
        simpa [abs_of_nonneg hYx0] using sq_le_sq.mpr (by simpa [abs_of_nonneg hYx0] using habs)
      rw [hYsq, le_div_iff₀ hDx] at hy2'
      linarith
  have hclosed : IsClosed (eggRegion a b w q) := by
    have hpoly_cont : Continuous (unifiedCubicPoly a b w q) := by
      unfold unifiedCubicPoly; fun_prop
    have heq : eggRegion a b w q =
        Prod.fst ⁻¹' Icc (-a) a ∩ {p | unifiedCubicPoly a b w q p ≤ 0} := by
      ext p; simp [eggRegion_def]
    rw [heq]
    exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_le hpoly_cont continuous_const)
  have hprod : MeasureTheory.volume (eggRegion a b w q) =
      ∫⁻ x in Icc (-a) a, ENNReal.ofReal (2 * Y x) := by
    change (MeasureTheory.volume.prod MeasureTheory.volume) (eggRegion a b w q) = _
    rw [Measure.prod_apply hclosed.measurableSet, ← lintegral_indicator measurableSet_Icc]
    congr 1; ext x
    by_cases hx : x ∈ Icc (-a) a
    · rw [indicator_of_mem hx, hslice x hx, Real.volume_Icc]; ring_nf
    · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' eggRegion a b w q = ∅ by ext; simp [hx],
        measure_empty]
  have hY_cont : ContinuousOn (fun x ↦ 2 * Y x) (Icc (-a) a) :=
    continuousOn_const.mul ((continuousOn_const.mul
      (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sqrt
      fun x hx ↦ (Real.sqrt_pos.mpr (hD_pos x hx)).ne')
  have hint : IntegrableOn (fun x ↦ 2 * Y x) (Icc (-a) a) := hY_cont.integrableOn_Icc
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Icc (-a) a)] fun x ↦ 2 * Y x :=
    (ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun x hx ↦ mul_nonneg zero_le_two (hY_nonneg x hx))
  rw [Measure.real, hprod, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x hx ↦
      mul_nonneg zero_le_two (hY_nonneg x hx)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  have hcov := intervalIntegral.integral_comp_mul_deriv'
    (a := π) (b := 0) (f := eggX a w q) (f' := deriv (eggX a w q)) (g := fun x ↦ 2 * Y x)
    (fun t _ ↦ hasDerivAt_deriv_eggX hqw_pos.le hqwa t)
    (continuous_deriv_eggX hqw_pos.le hqwa).continuousOn
    (hY_cont.mono (by rintro _ ⟨t, -, rfl⟩
                      exact (eggPoint_mem_unifiedEggLocus (b := b) ha hqw_pos.le hqwa.le t).2))
  have hf_pi : eggX a w q π = -a := by
    simpa using congrArg Prod.fst (eggPoint_pi (b := b) (w := w) (q := q) ha.le)
  have hf_zero : eggX a w q 0 = a := by
    simpa using congrArg Prod.fst (eggPoint_zero (b := b) (w := w) (q := q) ha.le)
  rw [hf_pi, hf_zero] at hcov
  rw [← hcov, eggAreaIntegral_eq_two_mul_integral_pi_zero, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_ge Real.pi_pos.le] at ht
  simp only [Function.comp_apply]
  set S : ℝ := √(a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2)
  have hrad : 0 < a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2 := eggRadicand_pos hqw_pos.le hqwa t
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad
  have hS_sq : S ^ 2 = a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 2 := Real.sq_sqrt hrad.le
  have hsum_pos : 0 < S + q ^ 2 * w * Real.cos t := by
    have hdiff : S ^ 2 - (q ^ 2 * w * Real.cos t) ^ 2 = a ^ 2 - q ^ 4 * w ^ 2 := by
      rw [mul_pow, hS_sq, Real.cos_sq']; ring
    have habs : |q ^ 2 * w * Real.cos t| < S := by
      simpa [abs_of_pos hS_pos] using sq_lt_sq.mp
        (by nlinarith : (q ^ 2 * w * Real.cos t) ^ 2 < S ^ 2)
    linarith [neg_abs_le (q ^ 2 * w * Real.cos t)]
  have hD_eq : D (eggX a w q t) = (S + q ^ 2 * w * Real.cos t) ^ 2 := by
    dsimp only [D]
    rw [eggX_def, add_sq, mul_pow, mul_pow, hS_sq, Real.cos_sq']
    dsimp only [S]; ring
  have ha2_eq : a ^ 2 - (eggX a w q t) ^ 2 =
      ((S + q ^ 2 * w * Real.cos t) * Real.sin t) ^ 2 := by
    calc a ^ 2 - (eggX a w q t) ^ 2
        = a ^ 2 - q ^ 4 * w ^ 2 * Real.sin t ^ 4 +
            2 * q ^ 2 * w * Real.sin t ^ 2 * Real.cos t * S - Real.cos t ^ 2 * S ^ 2 := by
          rw [eggX_def]; dsimp only [S]; ring
      _ = ((S + q ^ 2 * w * Real.cos t) * Real.sin t) ^ 2 := by
          rw [mul_pow, add_sq, mul_pow, mul_pow, hS_sq, Real.cos_sq']; ring
  have hY_eval : Y (eggX a w q t) = eggY b q t := by
    dsimp only [Y]
    rw [hD_eq, ha2_eq, Real.sqrt_sq hsum_pos.le,
      Real.sqrt_sq (mul_nonneg hsum_pos.le (Real.sin_nonneg_of_mem_Icc ht)), eggY_def]
    field_simp [hsum_pos.ne']
  rw [hY_eval]
  ring

end Papers.arxiv_2403_04944.HugelschafferCurve
end
end
