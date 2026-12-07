@[expose] public section

namespace ProbabilityTheory

section PiecewiseContinuousAndSubexpGrowth

open Filter MeasureTheory Set

open scoped Topology

theorem IsPiecewiseContinuous.exists_abs_le_mul_exp {f : ℝ → ℝ} (hf_pc : IsPiecewiseContinuous f)
    {δ : ℝ} (hf_sub : HasSubexpGrowthRate δ f) :
    ∃ B ≥ 0, ∀ x : ℝ, |f x| ≤ B * Real.exp (δ * |x|) := by
  have htop := Metric.tendsto_nhds.mp hf_sub.tendsto_atTop 1 zero_lt_one
  have hbot := Metric.tendsto_nhds.mp hf_sub.tendsto_atBot 1 zero_lt_one
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp htop
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp hbot
  let R : ℝ := max (|R₁| + 1) (|R₂| + 1)
  obtain ⟨M, hM⟩ := hf_pc.bddAbove_image_abs_Icc (-R) R
  let M' : ℝ := max 0 M * Real.exp (|δ| * R)
  refine ⟨max 1 M', by positivity, fun x ↦ ?_⟩
  by_cases hxR : |x| ≤ R
  · have hfx_M : |f x| ≤ max 0 M := (hM ⟨x, abs_le.mp hxR, rfl⟩).trans (le_max_right 0 M)
    have hexp_ge : 1 ≤ Real.exp (|δ| * R) * Real.exp (δ * |x|) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h1 : -(|δ| * |x|) ≤ δ * |x| := by
        rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le δ) (abs_nonneg x)
      linarith [mul_le_mul_of_nonneg_left hxR (abs_nonneg δ)]
    calc |f x| ≤ max 0 M * 1 := by rw [mul_one]; exact hfx_M
      _ ≤ max 0 M * (Real.exp (|δ| * R) * Real.exp (δ * |x|)) :=
          mul_le_mul_of_nonneg_left hexp_ge (le_max_left 0 M)
      _ = M' * Real.exp (δ * |x|) := by dsimp [M']; ring
      _ ≤ max 1 M' * Real.exp (δ * |x|) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 M') (Real.exp_nonneg _)
  · push Not at hxR
    have hratio : |f x| / Real.exp (δ * |x|) ≤ 1 := by
      rcases le_total 0 x with hx0 | hx0
      · have hxR' := (le_max_left (|R₁| + 1) (|R₂| + 1)).trans_lt hxR
        rw [abs_of_nonneg hx0] at hxR'
        have h := hR₁ x (by linarith [le_abs_self R₁])
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (Real.exp_pos _)] at h
        exact h.le
      · have hxR' := (le_max_right (|R₁| + 1) (|R₂| + 1)).trans_lt hxR
        rw [abs_of_nonpos hx0] at hxR'
        have h := hR₂ x (by linarith [neg_abs_le R₂])
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (Real.exp_pos _)] at h
        exact h.le
    have hfx : |f x| ≤ 1 * Real.exp (δ * |x|) := (div_le_iff₀ (Real.exp_pos _)).mp hratio
    exact hfx.trans (mul_le_mul_of_nonneg_right (le_max_left 1 M') (Real.exp_nonneg _))

end PiecewiseContinuousAndSubexpGrowth
end ProbabilityTheory
end
