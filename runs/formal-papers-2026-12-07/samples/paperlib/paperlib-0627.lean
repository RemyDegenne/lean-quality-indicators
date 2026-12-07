public section

namespace FractionalDelayDifferential

open Complex Filter Metric Real Set

open scoped Topology

section DelayIndependentAndBounds

theorem forall_re_nonneg_singleDelayCharPoly_ne_zero_of_eq_left {α a τ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : a < 0) (hτ : 0 ≤ τ) :
    ∀ z : ℂ, 0 ≤ z.re → singleDelayCharPoly α a a τ z ≠ 0 := by
  intro z hz_re hz_eq
  rcases eq_or_ne z 0 with rfl | hz_ne
  · rw [singleDelayCharPoly_zero hα0] at hz_eq
    exact (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by linarith))) hz_eq
  have hexp_norm : ‖Complex.exp (-z * (τ : ℂ))‖ ≤ 1 := norm_exp_neg_mul_le_one hτ hz_re
  have ha_norm : ‖(a : ℂ)‖ = -a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg ha]
  have hpow_eq : z ^ (α : ℂ) - (a : ℂ) = (a : ℂ) * Complex.exp (-z * (τ : ℂ)) := by
    rw [singleDelayCharPoly_apply] at hz_eq; linear_combination hz_eq
  have hrhs_le : ‖(a : ℂ) * Complex.exp (-z * (τ : ℂ))‖ ≤ -a := by
    rw [norm_mul, ha_norm]; nlinarith
  rcases hα1.lt_or_eq with hα_lt | rfl
  · have harg : |z.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hz_re
    have habs_mul : |z.arg * α| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hα0]
      exact (mul_le_mul_of_nonneg_right harg hα0.le).trans_lt (by nlinarith [Real.pi_pos])
    have hpow_pos : 0 < (z ^ (α : ℂ)).re := by
      rw [Complex.cpow_ofReal_re]
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz_ne) α)
        (Real.cos_pos_of_mem_Ioo (abs_lt.mp habs_mul))
    have hlt : -a < ‖z ^ (α : ℂ) - (a : ℂ)‖ :=
      (by simp; linarith : -a < (z ^ (α : ℂ) - (a : ℂ)).re).trans_le (Complex.re_le_norm _)
    rw [hpow_eq] at hlt; linarith
  · rcases hz_re.lt_or_eq with hz_pos | hz_zero
    · have hlt : -a < ‖z ^ ((1 : ℝ) : ℂ) - (a : ℂ)‖ :=
        (by simp; linarith : -a < (z ^ ((1 : ℝ) : ℂ) - (a : ℂ)).re).trans_le
          (Complex.re_le_norm _)
      rw [hpow_eq] at hlt; linarith
    · simp only [Complex.ofReal_one, Complex.cpow_one] at hpow_eq
      set w : ℂ := Complex.exp (-z * (τ : ℂ))
      have hw_norm : ‖w‖ = 1 := by
        dsimp only [w]; rw [Complex.norm_exp]
        have hre0 : (-z * (τ : ℂ)).re = 0 := by simp [← hz_zero]
        rw [hre0, Real.exp_zero]
      have hre_eq : -a = a * w.re := by simpa [← hz_zero] using congrArg Complex.re hpow_eq
      have hw_re : w.re = -1 := mul_left_cancel₀ ha.ne (by linarith : a * w.re = a * -1)
      have hw_nsq : Complex.normSq w = 1 := by rw [← Complex.sq_norm, hw_norm, one_pow]
      have hw_im : w.im = 0 := by rw [Complex.normSq_apply, hw_re] at hw_nsq; nlinarith
      have him_eq : z.im = a * w.im := by simpa using congrArg Complex.im hpow_eq
      exact hz_ne (Complex.ext (by simp [← hz_zero]) (by simp [him_eq, hw_im]))

end DelayIndependentAndBounds
end FractionalDelayDifferential
end
