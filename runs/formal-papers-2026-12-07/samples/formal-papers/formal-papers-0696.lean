namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set

open scoped Topology

theorem dimlessMFPT2_length {ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    dimlessMFPT2 ℓ κ δ ℓ = 0 := by
  rw [dimlessMFPT2_def]
  have h1 : (ℓ / ℓ - δ) / (1 - δ) = 1 := by rw [div_self hℓ, div_self hδ1]
  have h2 : κ - (κ / (1 - δ)) * (ℓ / ℓ - δ) = 0 := by
    rw [div_self hℓ]; field_simp [hδ1]; ring
  rw [h1, h2, mul_one, Real.exp_zero]; ring

end
end Papers.arxiv_2405_10698
