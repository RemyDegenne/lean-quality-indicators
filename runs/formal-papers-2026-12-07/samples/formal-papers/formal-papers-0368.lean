public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal Function

namespace Papers.arxiv_2407_11914

section LebesgueIntegration

theorem lintegral_linear_combination {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a b : ℝ≥0∞) {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ω, (a * f ω + b * g ω) ∂μ = a * ∫⁻ ω, f ω ∂μ + b * ∫⁻ ω, g ω ∂μ := by
  rw [lintegral_add_left (hf.const_mul a), lintegral_const_mul a hf,
    lintegral_const_mul b hg]

end LebesgueIntegration
end Papers.arxiv_2407_11914
end
