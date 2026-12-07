public section

open Bornology Filter Metric Set

open scoped ENNReal NNReal Topology

namespace Complex

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem IsLogHyperconvexExponent.mono {Ω : Set E} {α₁ α₂ : ℝ}
    (h : IsLogHyperconvexExponent Ω α₂) (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) :
    IsLogHyperconvexExponent Ω α₁ := by
  rcases hα₁.eq_or_lt with rfl | hα₁_pos
  · exact isLogHyperconvexExponent_zero Ω
  · obtain ⟨_, φ, hcont, hpsh, hneg, δ₂, ⟨hδ₂0, hδ₂1⟩, C, hC, hcollar⟩ := h
    have hα₂_pos : 0 < α₂ := hα₁_pos.trans_le hα
    let δ₁ : ℝ := min δ₂ (Real.exp (-1)) / 2
    have hδ₁_pos : 0 < δ₁ := half_pos (lt_min hδ₂0 (Real.exp_pos (-1)))
    have hδ₁_lt_δ₂ : δ₁ < δ₂ :=
      (half_lt_self (lt_min hδ₂0 (Real.exp_pos (-1)))).trans_le (min_le_left _ _)
    have hδ₁_lt_exp : δ₁ < Real.exp (-1) :=
      (half_lt_self (lt_min hδ₂0 (Real.exp_pos (-1)))).trans_le (min_le_right _ _)
    refine ⟨hα₁, φ, hcont, hpsh, hneg, δ₁, ⟨hδ₁_pos, hδ₁_lt_δ₂.trans hδ₂1⟩, C, hC,
      fun z hz hd ↦ ?_⟩
    have hbound := hcollar z hz (hd.trans hδ₁_lt_δ₂)
    rcases (infDist_nonneg (x := z) (s := frontier Ω)).eq_or_lt with hd0 | hd_pos
    · rw [← hd0, Real.log_zero, neg_zero, Real.zero_rpow (neg_ne_zero.mpr hα₂_pos.ne'),
        mul_zero] at hbound
      linarith [hneg z hz]
    · have hlog_lt : Real.log (infDist z (frontier Ω)) < -1 := by
        simpa using Real.log_lt_log hd_pos (hd.trans hδ₁_lt_exp)
      have h1_le : 1 ≤ -Real.log (infDist z (frontier Ω)) := by linarith
      exact hbound.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1_le (neg_le_neg hα)) hC.le)

end Defs
end Complex
end
