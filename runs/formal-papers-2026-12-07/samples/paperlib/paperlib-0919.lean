public section

noncomputable section

open MeasureTheory Filter Set

open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

theorem integrable_frobSqGrad_div_symmOUDensity {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    Integrable (fun c ↦ frobSqGrad (symmOUDensity N t μ₀) c / symmOUDensity N t μ₀ c)
      (goeCoordMeasure N) := by
  have hc1 := contDiff_symmOUDensity hN ht μ₀ hbd
  have hcont : Continuous
      (fun c ↦ frobSqGrad (symmOUDensity N t μ₀) c / symmOUDensity N t μ₀ c) :=
    (continuous_frobSqGrad_symmOUDensity hN ht μ₀ hbd).div hc1.continuous
      fun c ↦ (symmOUDensity_pos hN ht μ₀ hbd c).ne'
  set M := ouMatrixUpperBound N B₀ t
  set C := M * ((N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2)
  have hdom : Integrable (fun c ↦ C * ((N : ℝ) * B₀ ^ 2 + symFrobSq c)) (goeCoordMeasure N) :=
    ((integrable_const ((N : ℝ) * B₀ ^ 2)).add (integrable_symFrobSq_goe N)).const_mul C
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun c ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (frobSqGrad_nonneg _ c) (symmOUDensity_nonneg _ _ _ c))]
  refine (frobSqGrad_symmOUDensity_div_le hN ht μ₀ hbd c).trans ?_
  calc symmOUDensity N t μ₀ c *
        ((N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq c))
      ≤ M * ((N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq c)) :=
        mul_le_mul_of_nonneg_right (symmOUDensity_le hN ht μ₀ hbd c)
          (by have := symFrobSq_nonneg c; positivity)
    _ = C * ((N : ℝ) * B₀ ^ 2 + symFrobSq c) := by dsimp only [C]; ring

end ProbabilityTheory
end
end
