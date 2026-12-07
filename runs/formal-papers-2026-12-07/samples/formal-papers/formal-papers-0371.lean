@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set

open scoped Gradient RealInnerProductSpace ENNReal

namespace Optimization

section StochasticIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

lemma measurableSet_affineGradError [BorelSpace E] [SecondCountableTopology E]
    {F : E → ℝ} {g : Ξ → E → E} (hF : Continuous (∇ F)) (hg_meas : Measurable (Function.uncurry g))
    (τ₁ τ₂ : ℝ) :
    MeasurableSet {p : E × Ξ | ‖g p.2 p.1 - ∇ F p.1‖ ≤ τ₁ * ‖∇ F p.1‖ + τ₂} := by
  have h1 : Measurable (fun p : E × Ξ ↦ ‖g p.2 p.1 - ∇ F p.1‖) :=
    ((hg_meas.comp (measurable_snd.prodMk measurable_fst)).sub
      (hF.measurable.comp measurable_fst)).norm
  have h2 : Measurable (fun p : E × Ξ ↦ τ₁ * ‖∇ F p.1‖ + τ₂) :=
    (measurable_const.mul (hF.measurable.comp measurable_fst).norm).add measurable_const
  exact measurableSet_le h1 h2

end StochasticIntegrability
end Optimization
end
