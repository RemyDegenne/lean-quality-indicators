public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal Real RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2108_01368

lemma bind_gaussianMeasKernel_eq_withDensity {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    P.bind (gaussianMeasKernel A σ) =
      volume.withDensity (fun y => ENNReal.ofReal (mixtureMeasDensity P σ A y)) := by
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  ext s hs
  rw [Measure.bind_apply hs (gaussianMeasKernel A σ).aemeasurable, withDensity_apply _ hs]
  have hkern : ∀ x, gaussianMeasKernel A σ x s =
      ∫⁻ y, s.indicator (fun y => ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x) S y))
        y ∂volume := by
    intro x
    rw [gaussianMeasKernel_eq_withDensity hm hσ A x, withDensity_apply _ hs,
      ← lintegral_indicator hs, TauCeti.Probability.multivariateGaussianPDF_def]
  simp_rw [hkern]
  have hmeas_ind : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      s.indicator (fun y => ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A p.1) S y))
        p.2) := by
    have hdiff : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        p.2 - Matrix.toEuclideanLin A p.1) :=
      continuous_snd.sub
        ((Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.comp continuous_fst)
    have hquad : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ⟪p.2 - Matrix.toEuclideanLin A p.1,
          S⁻¹.toEuclideanLin (p.2 - Matrix.toEuclideanLin A p.1)⟫) :=
      hdiff.inner ((Matrix.toEuclideanLin S⁻¹).toContinuousLinearMap.continuous.comp hdiff)
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A p.1) S p.2) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
          TauCeti.Probability.multivariateGaussianPDFReal
            (Matrix.toEuclideanLin A p.1) S p.2) =
          fun p => ((2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
            Real.exp (-⟪p.2 - Matrix.toEuclideanLin A p.1,
              S⁻¹.toEuclideanLin (p.2 - Matrix.toEuclideanLin A p.1)⟫ / 2) := by
        ext p
        rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
      rw [heq]
      exact continuous_const.mul (Real.continuous_exp.comp ((hquad.neg).div_const 2))
    have hind : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        s.indicator (fun y => ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A p.1) S y))
          p.2) =
        (Set.univ ×ˢ s).indicator (fun p => ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal
            (Matrix.toEuclideanLin A p.1) S p.2)) := by
      ext ⟨x, y⟩
      by_cases hy : y ∈ s <;> simp [hy]
    rw [hind]
    exact hcont.measurable.ennreal_ofReal.indicator (MeasurableSet.univ.prod hs)
  rw [lintegral_lintegral_swap hmeas_ind.aemeasurable, ← lintegral_indicator hs]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ s
  · simp only [Set.indicator_of_mem hy]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDF_fixed hm hσ P A y)
      (ae_of_all _ fun _ => TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)).symm
  · simp [hy]

end Papers.arxiv_2108_01368
end
end
