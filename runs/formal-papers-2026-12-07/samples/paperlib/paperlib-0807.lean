@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology Complex

namespace ProbabilityTheory

section CameronMartinShift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

theorem hasLaw_log_rnDeriv_hilbertGaussian_left {K : H →L[ℝ] H} (hpos : K.IsPositive)
    (htc : K ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {h₁ h₂ : H} (hmem : h₂ - h₁ ∈ cameronMartinSubmodule K) :
    HasLaw (fun x : H ↦ Real.log (((hilbertGaussian h₂ K).rnDeriv (hilbertGaussian h₁ K) x).toReal))
      (gaussianReal (-(cameronMartinNorm K (h₂ - h₁) ^ 2 / 2))
        ⟨cameronMartinNorm K (h₂ - h₁) ^ 2, sq_nonneg _⟩)
      (hilbertGaussian h₁ K) := by
  obtain ⟨L, hL_meas, hL_left, hshift⟩ := hilbertGaussian_eq_withDensity_shift hpos htc hmem
  have hrn : (hilbertGaussian h₂ K).rnDeriv (hilbertGaussian h₁ K) =ᵐ[hilbertGaussian h₁ K]
      fun x ↦ ENNReal.ofReal (Real.exp (L x)) := by
    rw [hshift]
    exact Measure.rnDeriv_withDensity (hilbertGaussian h₁ K)
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hL_meas))
  refine hL_left.congr (hrn.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

end CameronMartinShift
end ProbabilityTheory
end
end
