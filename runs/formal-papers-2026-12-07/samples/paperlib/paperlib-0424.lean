@[expose] public section

open Filter Set Topology

open scoped BigOperators InnerProductSpace Matrix NNReal

namespace NeuralNetwork

section NonexpansiveCriteria

@[simp]
theorem matrixToEuclideanCLM_apply {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ)
    (x : EuclideanSpace ℝ (Fin c)) (i : Fin r) :
    matrixToEuclideanCLM W x i = ∑ j : Fin c, W i j * x j :=
  rfl

end NonexpansiveCriteria
end NeuralNetwork
end
