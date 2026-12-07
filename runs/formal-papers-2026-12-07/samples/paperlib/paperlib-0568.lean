public section

open scoped BigOperators Finset NNReal Nat RealInnerProductSpace ENNReal

open MeasureTheory ProbabilityTheory Filter Topology InformationTheory

open PaperLib.MeasureTheory (coeFn_mvPolynomialEvalLp
  integrable_mvPolynomial_of_exists_integrable_exp isFiniteMeasure_of_exists_integrable_exp
  memLp_mvPolynomial_of_exists_integrable_exp mvPolynomialEvalLp totalDegSubspaceLp
  totalDegSubspaceLp_def)

open PaperLib.MvPolynomial (mem_totalDegSubmodule_iff totalDegSubmodule)

open PaperLib.ProbabilityTheory (eval_scaledMvHermite exists_integrable_exp_piGaussianReal
  mem_totalDegMultiIndexFinset_iff mvPolynomialEvalLp_scaledMvHermite
  orthonormal_scaledGaussianHermitePiBasis piGaussianReal scaledGaussianHermitePiBasis
  scaledMvHermite totalDegMultiIndexFinset totalDegSubmodule_eq_span_scaledMvHermite
  totalDegSubspaceLp_eq_span_scaledGaussianHermitePiBasis)

namespace MeasureTheory

section LowDegreeProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isGreatest_sq_integral_unitSphere_lowDegreeChiSqDiv {μ ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) ν}
    {D : ℕ} (h : HasLowDegreeLikelihoodRatio μ ν hexp D) :
    IsGreatest
      {r : ℝ | ∃ p ∈ totalDegSubmodule ι D,
        ∫ x, MvPolynomial.eval x p ^ 2 ∂ν = 1 ∧ r = (∫ x, MvPolynomial.eval x p ∂μ) ^ 2 - 1}
      (lowDegreeChiSqDiv μ ν hexp D).toReal := by
  have hg := isLowDegreeLikelihoodRatio_lowDegreeLikelihoodRatio h
  have hmax := hg.isGreatest_integral_unitSphere
  rw [toReal_lowDegreeChiSqDiv h]
  refine ⟨?_, ?_⟩
  · rcases hmax.1 with ⟨p, hp, hp_norm, hval⟩
    exact ⟨p, hp, hp_norm, by rw [← hval]⟩
  · rintro r ⟨p, hp, hp_norm, rfl⟩
    have hle := hg.sq_integral_eval_le hp
    rw [hp_norm, mul_one] at hle
    linarith

end LowDegreeProjection
end MeasureTheory
end
