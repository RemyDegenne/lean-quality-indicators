public section

noncomputable section

namespace PaperLib.StarShapedSobolev

open Filter MeasureTheory Metric Set TauCeti.PDE Topology

open scoped ContDiff ENNReal Gradient InnerProductSpace Real

section PayneSchaeferInterpolation

theorem IsOrthogonalSliceConvex.sqrt_integral_pow_four_le_trace_add_grad
    {D : GaussGreenBundle 2} {b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))}
    (hD : IsOrthogonalSliceConvex D b) {V : EuclideanSpace ℝ (Fin 2) → ℝ} (hV : ContDiff ℝ 1 V) :
    Real.sqrt (∫ x in D.interiorSet, V x ^ 4 ∂D.interiorMeasure) ≤
      (Real.sqrt 2 / 4) * ∫ x in D.boundarySet, V x ^ 2 ∂D.boundaryMeasure +
        (Real.sqrt 2 / 2) *
          (Real.sqrt (∫ x in D.interiorSet, V x ^ 2 ∂D.interiorMeasure) *
            Real.sqrt (∫ x in D.interiorSet, ‖gradient V x‖ ^ 2 ∂D.interiorMeasure)) := by
  have hcs := hD.sqrt_integral_pow_four_le_cs_sum hV
  have hgrad_cont : Continuous (gradient V) := (contDiff_gradient (k := 0) hV).continuous
  have h_prod := setIntegral_mul_le_sqrt_mul_sqrt_of_continuousOn hD.isOpen hD.isBounded
    hV.continuous.abs.continuousOn hgrad_cont.norm.continuousOn
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ norm_nonneg _)
  simp only [sq_abs] at h_prod
  rw [hD.interiorMeasure_eq] at hcs ⊢
  exact hcs.trans (add_le_add_right (mul_le_mul_of_nonneg_left h_prod (by positivity)) _)

end PayneSchaeferInterpolation
end PaperLib.StarShapedSobolev
end
end
