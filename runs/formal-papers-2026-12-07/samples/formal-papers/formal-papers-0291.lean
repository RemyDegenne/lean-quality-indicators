public section

namespace Papers.arxiv_2506_14932

open MeasureTheory

section MeasureBridge

theorem setIntegral_sphere_eq_integral_toSphere {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin d) → F) :
    ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f c ∂μHE[d - 1] =
      ∫ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        f (c : EuclideanSpace ℝ (Fin d))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have hmeas :
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (Metric.sphere 0 1) =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.map (↑) := by
    have h := TauCeti.euclideanHausdorffMeasure_restrict_sphere
      (E := EuclideanSpace ℝ (Fin d))
    simpa [finrank_euclideanSpace_fin] using h
  have hemb :
      MeasurableEmbedding
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
          EuclideanSpace ℝ (Fin d)) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  rw [hmeas, hemb.integral_map]

end MeasureBridge
end Papers.arxiv_2506_14932
end
