public section

noncomputable section

namespace Papers.arxiv_2306_10604

open MeasureTheory Set TopologicalSpace

open scoped ENNReal InnerProductSpace NNReal

theorem toroidalRad_eq_dist_orthoPlaneProj (i : Fin 3) (x₀ x : Euclid3) :
    toroidalRad i x₀ x = dist (orthoPlaneProj i x) (orthoPlaneProj i x₀) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [toroidalRad, Real.norm_eq_abs, sq_abs]

end Papers.arxiv_2306_10604
end
end
