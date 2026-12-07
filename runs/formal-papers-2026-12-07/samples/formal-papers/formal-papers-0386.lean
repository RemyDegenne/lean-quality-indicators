public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology

open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2402_16062

section AlphaHarmonic

theorem alphaHarmonicOp_comp_mul_unit (α : ℝ) {f : ℂ → ℂ} {c z : ℂ} (hc : ‖c‖ = 1)
    (hf : ContDiffAt ℝ 2 f (z * c)) :
    alphaHarmonicOp α (fun w ↦ f (w * c)) z = alphaHarmonicOp α f (z * c) := by
  have hc_mul : c * star c = 1 := by
    rw [RCLike.star_def, mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  have hmul_cont : Continuous (fun w : ℂ ↦ w * c) := continuous_id.mul continuous_const
  have hf_nhds : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f (w * c) := by
    have hdiff : ∀ᶠ y in 𝓝 (z * c), DifferentiableAt ℝ f y :=
      (hf.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    exact hmul_cont.continuousAt.eventually hdiff
  have hf_diff : DifferentiableAt ℝ f (z * c) := hf.differentiableAt (by norm_num)
  have hfbar_diff : DifferentiableAt ℝ (planarWirtingerDerivBar f) (z * c) := by
    have hfderiv : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y) (z * c) :=
      (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    rw [show planarWirtingerDerivBar f =
        fun y ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f y 1 + I * fderiv ℝ f y I) from
      funext (planarWirtingerDerivBar_eq_fderiv f)]
    exact ((hfderiv.clm_apply (differentiableAt_const 1)).add
      ((differentiableAt_const I).mul (hfderiv.clm_apply (differentiableAt_const I)))).const_mul _
  have hbar_eq : planarWirtingerDerivBar (fun w ↦ f (w * c)) =ᶠ[𝓝 z]
      fun w ↦ star c * planarWirtingerDerivBar f (w * c) := by
    filter_upwards [hf_nhds] with w hw
    exact planarWirtingerDerivBar_comp_mul_const hw
  have hnorm : ‖z * c‖ = ‖z‖ := by rw [norm_mul, hc, mul_one]
  rw [alphaHarmonicOp_def, alphaHarmonicOp_def, hnorm,
    planarWirtingerDeriv_comp_mul_const hf_diff,
    planarWirtingerDerivBar_comp_mul_const hf_diff,
    hbar_eq.planarWirtingerDeriv,
    planarWirtingerDeriv_const_mul (f := fun w ↦ planarWirtingerDerivBar f (w * c))
      (hfbar_diff.comp z (differentiableAt_id.mul (differentiableAt_const c))),
    planarWirtingerDeriv_comp_mul_const hfbar_diff]
  simp only [star_mul']
  linear_combination
    ((((1 - ‖z‖ ^ 2) ^ (-α) : ℝ) : ℂ) * planarWirtingerDeriv (planarWirtingerDerivBar f) (z * c)) *
      hc_mul

end AlphaHarmonic
end Papers.arxiv_2402_16062
end
end
