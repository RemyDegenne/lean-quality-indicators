public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset

open scoped ENNReal NNReal Topology

section Theorem31Counterexamples

theorem isLinearMeanFieldSetup_threeClass (c : Matrix (Fin 3) (Fin 3) ℝ)
    (hc_nn : ∀ k l, 0 ≤ c k l) (hrow : ∀ k, ∑ l, c k l ≤ 1 / 2) :
    IsLinearMeanFieldSetup
      (canonicalMeasure (N := 3) threeClassFeatureMeasure constOneInfluencerMeasure 1 1)
      c (Matrix.of fun _ _ ↦ 1 / 2) (canonicalFeatures 0) := by
  have _ := isProbabilityMeasure_canonicalMeasure (N := 3) (M := 1) threeClassFeatureMeasure
    constOneInfluencerMeasure 1 (by omega)
  exact isLinearMeanFieldSetup_of_hasLaw_uniformClass (by norm_num : (0 : ℝ) < 1 / 2) c hc_nn
    (fun k ↦ by linarith [hrow k]) (measurable_canonicalFeatures 0)
    (hasLaw_canonicalFeatures (M := 1) threeClassFeatureMeasure constOneInfluencerMeasure 1
      (by omega) 0)

end Theorem31Counterexamples
end Papers.arxiv_2306_16553
end
end
