public section

namespace Papers.arxiv_2210_05823

open Complex Filter Metric Set

open scoped ComplexConjugate ENNReal NNReal Real Topology

theorem isBirkhoffOrthogonal_lp_iff_tsum_birkhoffTerm_eq_zero {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {x y : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)} :
    NormedSpace.IsBirkhoffOrthogonal ℂ x y ↔ (∑' k : ℕ, birkhoffTerm p (x k) (y k)) = 0 := by
  constructor
  · intro horth
    have hsum := summable_birkhoffTerm hp x y
    refine Complex.ext ((Complex.re_tsum hsum).trans
      (tsum_re_birkhoffTerm_eq_zero_of_isBirkhoffOrthogonal hp horth)) ?_
    rw [Complex.im_tsum hsum, ← show (fun k : ℕ ↦
        (birkhoffTerm p (x k) (((-Complex.I) • y) k)).re) =
        fun k : ℕ ↦ (birkhoffTerm p (x k) (y k)).im from funext fun k ↦ by
      change (birkhoffTerm p (x k) ((-Complex.I) * y k)).re = _; rw [birkhoffTerm_mul_right]; simp]
    exact tsum_re_birkhoffTerm_eq_zero_of_isBirkhoffOrthogonal hp (horth.smul_right (-Complex.I))
  · intro htsum
    rcases eq_or_ne x 0 with rfl | hx; · exact NormedSpace.isBirkhoffOrthogonal_zero_left y
    refine NormedSpace.isBirkhoffOrthogonal_def.mpr fun c ↦ ?_
    have hx_pos := lt_of_le_of_ne (lp.norm_nonneg' x) (Ne.symm (lp.norm_eq_zero_iff.not.mpr hx))
    have hlin : (∑' k : ℕ, birkhoffTerm p (x k) ((x + c • y) k)) = ((‖x‖ ^ p : ℝ) : ℂ) := by
      rw [show (fun k : ℕ ↦ birkhoffTerm p (x k) ((x + c • y) k)) =
          fun k : ℕ ↦ birkhoffTerm p (x k) (x k) + c * birkhoffTerm p (x k) (y k) from
        funext fun k ↦ by
          change birkhoffTerm p (x k) (x k + c * y k) = _
          rw [birkhoffTerm_add_right, birkhoffTerm_mul_right],
        (summable_birkhoffTerm hp x x).tsum_add ((summable_birkhoffTerm hp x y).mul_left c),
        tsum_mul_left, htsum, mul_zero, add_zero, tsum_birkhoffTerm_self hp x]
    have hle : ‖x‖ ^ p ≤ ‖x‖ ^ (p - 1) * ‖x + c • y‖ :=
      (by rw [hlin, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] :
        ‖x‖ ^ p = ‖∑' k : ℕ, birkhoffTerm p (x k) ((x + c • y) k)‖).trans_le <|
        (norm_tsum_le_tsum_norm
          (summable_and_tsum_norm_birkhoffTerm_le hp x (x + c • y)).1).trans
          (summable_and_tsum_norm_birkhoffTerm_le hp x (x + c • y)).2
    have hxp : ‖x‖ ^ p = ‖x‖ ^ (p - 1) * ‖x‖ := by
      rw [← Real.rpow_add_one hx_pos.ne' (p - 1)]; ring_nf
    exact le_of_mul_le_mul_left (hxp ▸ hle) (Real.rpow_pos_of_pos hx_pos _)

end Papers.arxiv_2210_05823
end
