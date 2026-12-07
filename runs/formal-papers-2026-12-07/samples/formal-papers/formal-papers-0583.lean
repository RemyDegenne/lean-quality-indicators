public section

namespace Papers.arxiv_2412_14657

open Real Set MeasureTheory

open scoped Real ENNReal

theorem wavenumberCouplingIntegrand_anti_radius_of_one_lt {m : ℝ} (hm : 1 < m)
    {k₁ k₂ : ℝ × ℝ} (hk₂ : k₂ ∈ closedUnitDisk)
    (hr : k₁.1 ^ 2 + k₁.2 ^ 2 ≤ k₂.1 ^ 2 + k₂.2 ^ 2) :
    wavenumberCouplingIntegrand m k₂ ≤ wavenumberCouplingIntegrand m k₁ := by
  rcases eq_or_lt_of_le hr with heq | hlt
  · rw [wavenumberCouplingIntegrand_apply, wavenumberCouplingIntegrand_apply,
      show 1 - k₂.1 ^ 2 - k₂.2 ^ 2 = 1 - k₁.1 ^ 2 - k₁.2 ^ 2 by linarith]
  · exact le_of_lt (wavenumberCouplingIntegrand_strictAnti_radius_of_one_lt hm hk₂ hlt)

end Papers.arxiv_2412_14657
end
