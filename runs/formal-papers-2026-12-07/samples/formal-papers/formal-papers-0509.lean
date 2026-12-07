@[expose] public section

open Filter Function MeasureTheory Set Topology

open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2310_17584

section ClassificationNeuralODE

theorem quadraticClassLoss_def {M d : ℕ}
    (y_target : Fin M → StateVec d) (i : Fin M) (x : StateVec d) :
    quadraticClassLoss y_target i x = (1 / 2 : ℝ) * ‖x - y_target i‖ ^ 2 := rfl

end ClassificationNeuralODE
end Papers.arxiv_2310_17584
end
