public section

noncomputable section

namespace Papers.arxiv_2512_18511

open Filter InnerProductSpace MeasureTheory Metric Module PaperLib.Optimization
  ProbabilityTheory Set

open scoped ENNReal Gradient RealInnerProductSpace

section ConstantDeltaErratum

theorem errata_theorem1_noiseless_constant_delta_disproof :
    ¬ ∀ (f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ),
        HasSmoothStochasticCost 1 f →
        HasBoundedCostVariance 0 0 f (Measure.dirac ()) →
        (∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ expectedObjective f (Measure.dirac ()) x) →
        ∃ (δ : ℝ), 0 < δ ∧
          ∃ (C : ℝ) (k : ℕ) (T₀ : ℕ), ∀ T : ℕ, T₀ ≤ T →
            avgExpectedGradNorm f (Measure.dirac ())
              (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ()))
              (comparisonSGDIterate f δ (Real.sqrt (T : ℝ))⁻¹ 0
                (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2)) T ≤
              C * (Real.log ((T : ℝ) + 2)) ^ k * (Real.sqrt (T : ℝ))⁻¹ := by
  intro h
  have hlow : ∀ x : E1, 0 ≤ expectedObjective quadUnitCost D1Unit x := fun x ↦ by
    rw [expectedObjective_quadUnitCost]; positivity
  obtain ⟨δ, hδ, C, k, T₀, hrate⟩ :=
    h quadUnitCost hasSmoothStochasticCost_quadUnitCost
      (hasBoundedCostVariance_quadUnitCost le_rfl le_rfl) hlow
  exact quadUnitCost_not_polylog_noiseless_bound hδ hrate

end ConstantDeltaErratum
end Papers.arxiv_2512_18511
end
end
