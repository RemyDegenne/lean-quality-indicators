public section

open Filter Function Metric Set TopologicalSpace

open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2609_30821

theorem evalPoincarePolyField_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    evalPoincarePolyField f y = evalPolyField (poincarePolyField f) y := by rfl

end Papers.arxiv_2609_30821
end
