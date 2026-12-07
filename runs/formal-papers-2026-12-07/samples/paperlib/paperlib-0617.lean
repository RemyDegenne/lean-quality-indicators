public section

noncomputable section

open Filter MeasureTheory Real Set

open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

theorem cdf_johnsonSBMeasure_of_mem {γ δ lam ξ x : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hx : x ∈ Ioo ξ (ξ + lam)) :
    cdf (johnsonSBMeasure γ δ lam ξ) x =
      cdf (gaussianReal 0 1) (γ + δ * Real.log ((x - ξ) / (ξ + lam - x))) := by
  have hu : (x - ξ) / lam ∈ Ioo 0 1 := by
    refine ⟨div_pos (sub_pos.mpr hx.1) hlam, ?_⟩
    rw [div_lt_one hlam]
    linarith [hx.2]
  have h1u : 1 - (x - ξ) / lam = (ξ + lam - x) / lam := by
    field_simp [hlam.ne']
    ring
  have hratio : ((x - ξ) / lam) / (1 - (x - ξ) / lam) = (x - ξ) / (ξ + lam - x) := by
    rw [h1u, div_div_div_cancel_right₀ hlam.ne']
  have hv : NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _) ≠ 0 := by
    intro h
    have : (δ⁻¹) ^ 2 = 0 := congrArg NNReal.toReal h
    exact (pow_ne_zero 2 (inv_ne_zero hδ.ne')) this
  have hstd : (Real.log ((x - ξ) / (ξ + lam - x)) - (-γ / δ)) / √(((δ⁻¹) ^ 2 : ℝ)) =
      γ + δ * Real.log ((x - ξ) / (ξ + lam - x)) := by
    rw [Real.sqrt_sq (inv_nonneg.mpr hδ.le)]
    field_simp [hδ.ne']
    ring
  rw [johnsonSBMeasure_of_pos hδ hlam,
    TauCeti.Probability.cdf_map_affine_of_pos hlam x,
    TauCeti.Probability.cdf_logitNormalMeasure hu, hratio,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (-γ / δ) hv]
  simp only [NNReal.coe_mk]
  rw [hstd]

end ProbabilityTheory
end
end
