@[expose] public section

namespace Dynamics

open scoped Matrix

section QuadraticRoots

theorem exists_roots_quadratic_of_eval_one_neg {B C : ℝ} (h1 : 1 + B + C < 0) :
    ∃ r₁ r₂ : ℝ, (∀ x : ℝ, x ^ 2 + B * x + C = (x - r₁) * (x - r₂)) ∧ 1 < r₁ := by
  have hdisc : 0 < B ^ 2 - 4 * C := by nlinarith [sq_nonneg (B + 2)]
  let d : ℝ := Real.sqrt (B ^ 2 - 4 * C)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc
  have hd_sq : d ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt hdisc.le
  refine ⟨(-B + d) / 2, (-B - d) / 2, fun x ↦ ?_, ?_⟩
  · linear_combination (1 / 4 : ℝ) * hd_sq
  · have hd2 : (B + 2) ^ 2 < d ^ 2 := by rw [hd_sq]; linarith
    have hlt_d : B + 2 < d := by
      by_cases hB : B + 2 < 0
      · exact hB.trans hd_pos
      · have hB0 : 0 ≤ B + 2 := not_lt.mp hB
        have hprod : (d - (B + 2)) * (d + (B + 2)) > 0 := by linarith
        linarith [(mul_pos_iff_of_pos_right (by linarith : 0 < d + (B + 2))).mp hprod]
    linarith

end QuadraticRoots
end Dynamics
end
