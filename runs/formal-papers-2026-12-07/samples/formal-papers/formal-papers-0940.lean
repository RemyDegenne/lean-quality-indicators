public section

namespace Papers.arxiv_2106_14782

open Asymptotics Combinatorics.Analytic Filter Finset MeasureTheory PowerSeries Set

open scoped Topology Real Interval Asymptotics

theorem norm_heightRatio_lt_one_on_delta {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)) :
    1 + 2 * analyticUBParam 1 z ≠ 0 ∧ ‖heightRatio (analyticUBParam 1 z)‖ < 1 := by
  have hz_rad : ‖z / (ubRadius 1 : ℂ)‖ < ubDeltaOuter 1 := hz.1
  have hrad_val : ubRadius 1 = 1 / 5 := by rw [ubRadius_def]; norm_num
  have hout_val : ubDeltaOuter 1 = 11 / 10 := by rw [ubDeltaOuter_def]; norm_num
  have hz_norm : ‖z‖ < 11 / 50 := by
    rw [norm_div, hrad_val, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num),
      hout_val, div_lt_iff₀ (by norm_num)] at hz_rad
    linarith
  have h1z_ge : (39 / 50 : ℝ) < ‖1 - z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at htri; linarith
  have h15z_le : ‖1 - 5 * z‖ < 21 / 10 := by
    have htri := norm_sub_le (1 : ℂ) (5 * z)
    rw [norm_one, norm_mul, Complex.norm_ofNat] at htri; linarith
  set p := (1 - z) ^ (1 / 2 : ℂ)
  set q := (1 - 5 * z) ^ (1 / 2 : ℂ)
  have hp_slit : 1 - z ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm z]
  have hq_slit : 1 - 5 * z ∈ Complex.slitPlane := by
    have h15 : 1 - 5 * z = 1 - z / (ubRadius 1 : ℂ) := by
      rw [hrad_val]; push_cast; field_simp
    rw [h15]
    exact one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos 1).le hz
  have hp_sq : ‖p‖ ^ 2 = ‖1 - z‖ := by
    have h1 : p ^ 2 = 1 - z := by
      dsimp [p]
      have him : (Complex.log (1 - z) * (1 / 2 : ℂ)).im = (1 - z).arg / 2 := by
        have hl : Complex.log (1 - z) =
            (Real.log ‖1 - z‖ : ℂ) + ((1 - z).arg : ℂ) * Complex.I := by
          rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
        rw [hl]
        have hrw : ((Real.log ‖1 - z‖ : ℂ) + ((1 - z).arg : ℂ) * Complex.I) * (1 / 2 : ℂ) =
            ((Real.log ‖1 - z‖ / 2 : ℝ) : ℂ) + (((1 - z).arg / 2 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hrw]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re]
        ring
      rw [← Complex.cpow_natCast, ← Complex.cpow_mul]
      · norm_num
      · rw [him]; linarith [Complex.neg_pi_lt_arg (1 - z), Real.pi_pos]
      · rw [him]; linarith [Complex.arg_le_pi (1 - z), Real.pi_pos]
    rw [← norm_pow, h1]
  have hq_sq : ‖q‖ ^ 2 = ‖1 - 5 * z‖ := by
    have hpos : 0 < ‖1 - 5 * z‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hq_slit)
    have hnorm : ‖q‖ = ‖1 - 5 * z‖ ^ (1 / 2 : ℝ) := by
      dsimp [q]
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hq_slit),
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_exp, Complex.mul_re, Complex.log_re, Complex.ofReal_re,
        Complex.log_im, Complex.ofReal_im, mul_zero, sub_zero, Real.rpow_def_of_pos hpos]
    rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  have h3p_gt_q : ‖q‖ ^ 2 < 3 * ‖p‖ ^ 2 := by linarith
  set v := analyticUBParam 1 z
  have hv_lt1 : ‖v‖ < 1 := norm_analyticUBParam_lt_one 1 hz
  have hv_eq : v = (p - q) / (p + q) := by
    dsimp [v, p, q]; rw [analyticUBParam_def]; push_cast; ring_nf
  have hpq_ne : p + q ≠ 0 := by
    intro h0
    have hv0 : v = 0 := by rw [hv_eq, h0, div_zero]
    have hquad := analyticUBParam_quad_eq 1 hz
    rw [show analyticUBParam 1 z = v from rfl, hv0] at hquad
    have hz0 : z = 0 := by simpa using hquad
    subst hz0
    have hp1 : p = 1 := by dsimp [p]; simp
    have hq1 : q = 1 := by dsimp [q]; simp
    rw [hp1, hq1] at h0; norm_num at h0
  have hquad_pos : 0 < 1 + ‖v‖ ^ 2 + 4 * v.re := by
    have hpq_pos : 0 < ‖p + q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpq_ne)
    have hpar : (1 + ‖v‖ ^ 2 + 4 * v.re) * ‖p + q‖ ^ 2 = 2 * (3 * ‖p‖ ^ 2 - ‖q‖ ^ 2) := by
      have hv_re : v.re = (‖p‖ ^ 2 - ‖q‖ ^ 2) / ‖p + q‖ ^ 2 := by
        rw [hv_eq, Complex.div_re, ← Complex.sq_norm]
        field_simp [hpq_pos.ne']
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
          Complex.sub_im, Complex.add_im]
        ring
      have hv_n2 : ‖v‖ ^ 2 = ‖p - q‖ ^ 2 / ‖p + q‖ ^ 2 := by
        rw [hv_eq, norm_div, div_pow]
      have hsum_pq : ‖p + q‖ ^ 2 + ‖p - q‖ ^ 2 = 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
          Complex.add_im, Complex.sub_im]
        ring
      rw [hv_re, hv_n2]; field_simp [hpq_pos.ne']; linarith [hsum_pq]
    nlinarith
  have hdiff_sq : ‖1 + 2 * v‖ ^ 2 - ‖v * (v + 2)‖ ^ 2 =
      (1 - ‖v‖ ^ 2) * (1 + ‖v‖ ^ 2 + 4 * v.re) := by
    rw [norm_mul, mul_pow, two_mul, show (2 : ℂ) = 1 + 1 by norm_num]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    ring
  have h1v_sq_lt : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
  have hdiff_pos : 0 < ‖1 + 2 * v‖ ^ 2 - ‖v * (v + 2)‖ ^ 2 :=
    hdiff_sq ▸ mul_pos (by linarith) hquad_pos
  have hden_pos : 0 < ‖1 + 2 * v‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖1 + 2 * v‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hdiff_pos; nlinarith [sq_nonneg ‖v * (v + 2)‖]
  have hlt_norm : ‖v * (v + 2)‖ < ‖1 + 2 * v‖ := by
    nlinarith [norm_nonneg (v * (v + 2)), hden_pos, hdiff_pos]
  exact ⟨norm_pos_iff.mp hden_pos, by
    rw [heightRatio_def, norm_div, div_lt_one hden_pos]; exact hlt_norm⟩

end Papers.arxiv_2106_14782
end
