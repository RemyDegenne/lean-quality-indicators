public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_00923

theorem tendsto_pow_mul_erfc_atTop (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ n * TauCeti.Real.erfc x) atTop (𝓝 0) := by
  have hbound : Tendsto (fun x : ℝ ↦ (1 / √π) * (x ^ n * exp (-x ^ 2))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_sq_atTop n).const_mul (1 / √π)
  refine squeeze_zero'
    (eventually_ge_atTop 1 |>.mono fun x hx ↦ mul_nonneg (by positivity) (erfc_nonneg x))
    (eventually_ge_atTop 1 |>.mono fun x hx ↦ ?_) hbound
  calc
    x ^ n * TauCeti.Real.erfc x ≤ x ^ n * ((1 / √π) * exp (-x ^ 2)) :=
      mul_le_mul_of_nonneg_left (erfc_le_inv_sqrt_pi_mul_exp_neg_sq hx) (by positivity)
    _ = (1 / √π) * (x ^ n * exp (-x ^ 2)) := by ring

end Papers.arxiv_2212_00923
end
end
