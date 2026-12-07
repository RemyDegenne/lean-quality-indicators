public section

open Filter MeasureTheory Set Topology

open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_12283

theorem norm_toComplex (p : EuclideanSpace ℝ (Fin 2)) : ‖toComplex p‖ = ‖p‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

end Papers.arxiv_2609_12283
end
