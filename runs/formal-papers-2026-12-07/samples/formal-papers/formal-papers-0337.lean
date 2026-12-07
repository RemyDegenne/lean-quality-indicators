public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set

open scoped BigOperators ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2409_09498

section DiscreteParetoQuantiles

theorem tendsto_renewalQuantile_discretePareto_div_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun h : ℕ ↦ renewalQuantile (discreteParetoMeasure α) h / (h : ℝ) ^ (1 / α))
      atTop (𝓝 ((α * (riemannZeta (1 + α)).re) ^ (-(1 / α)))) := by
  have hht := hasHeavyTail_discreteParetoMeasure hα0 hα1
  have hZ : 0 < (riemannZeta (1 + α)).re := by
    simpa [discreteParetoRealConst_def] using discreteParetoRealConst_pos hα0
  have hc_pos : 0 < α * (riemannZeta (1 + α)).re := mul_pos hα0 hZ
  have hdiv := hht.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile.div
    ((tendsto_tailFactor_discretePareto hα0).comp hht.tendsto_renewalQuantile_atTop)
    (inv_ne_zero hc_pos.ne')
  rw [one_div, inv_inv] at hdiv
  have hrpow := (Real.continuousAt_rpow_const _ (-(1 / α)) (Or.inl hc_pos.ne')).tendsto.comp hdiv
  simp only [Function.comp_def] at hrpow
  obtain ⟨n₀, _, hn₀⟩ := hht.exists_one_lt_renewalQuantile
  refine hrpow.congr' ?_; filter_upwards [eventually_ge_atTop n₀] with h hh
  obtain ⟨hbh1, hℓ_pos, _⟩ := hn₀ h hh
  have hbh0 : 0 < renewalQuantile (discreteParetoMeasure α) h := zero_lt_one.trans hbh1
  have hh0 : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  dsimp only [Pi.div_apply]
  rw [mul_div_cancel_right₀ _ hℓ_pos.ne',
    Real.mul_rpow hh0.le (Real.rpow_nonneg hbh0.le (-α)), ← Real.rpow_mul hbh0.le,
    show (-α) * (-(1 / α)) = 1 by field_simp [hα0.ne'],
    Real.rpow_one, Real.rpow_neg hh0.le, inv_mul_eq_div]

end DiscreteParetoQuantiles
end Papers.arxiv_2409_09498
end
end
