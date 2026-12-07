public section

noncomputable section

open Filter MeasureTheory Polynomial

open scoped ContDiff Topology

namespace Papers.arxiv_2609_12006

section PDEOperators

theorem hasDerivAt_intervalIntegral_of_contDiff
    {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ F p.1 p.2)) (a b t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x in a..b, F τ x) (∫ x in a..b, deriv (fun τ ↦ F τ x) t) t := by
  have hfderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (x₀ := t) (a := a) (b := b) univ_mem
    (hF.contDiffOn.mono (Set.subset_univ _))
  have hint : IntervalIntegrable (fun x ↦ fderiv ℝ (fun τ ↦ F τ x) t) volume a b := by
    have hcomp : (fun x ↦ fderiv ℝ (fun τ ↦ F τ x) t) =
        fun x ↦ (fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (t, x)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
      funext x; exact ContinuousLinearMap.ext fun v ↦ by
        have h1 := ((hF.differentiable one_ne_zero (t, x)).hasFDerivAt).comp t
          ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) (E := ℝ) x t))
        exact congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v) h1.fderiv
    rw [hcomp]; exact (((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp ((hF.continuous_fderiv (by norm_num)).comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable a b
  have hderiv := hfderiv.hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply hint (1 : ℝ)] at hderiv; simpa using hderiv

end PDEOperators
end Papers.arxiv_2609_12006
end
end
