public section

noncomputable section

namespace Sinc

open Complex Filter MeasureTheory Set

open scoped Topology

theorem isConnected_deDomain (a b : ℝ) {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    IsConnected (deDomain a b d) := by
  have hconv : Convex ℝ (Quadrature.openStrip d) := fun z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hsum ↦ by
    rw [Quadrature.mem_openStrip_iff] at hz₁ hz₂ ⊢
    simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    have htri : |c₁ * z₁.im + c₂ * z₂.im| ≤ c₁ * |z₁.im| + c₂ * |z₂.im| := by
      simpa [abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂] using
        abs_add_le (c₁ * z₁.im) (c₂ * z₂.im)
    rcases hc₁.eq_or_lt with rfl | hc₁'
    · simpa [show c₂ = 1 by linarith] using hz₂
    · linarith [add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz₁ hc₁')
        (mul_le_mul_of_nonneg_left hz₂.le hc₂),
        show c₁ * d + c₂ * d = d by rw [← add_mul, hsum, one_mul]]
  exact (hconv.isConnected ⟨0, by simpa using hd0⟩).image _
    ((continuousOn_deTransform_closedStrip a b hd0 hdπ).mono
      (Quadrature.openStrip_subset_closedStrip d))

end Sinc
end
end
