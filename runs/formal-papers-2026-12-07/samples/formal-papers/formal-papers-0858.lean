public section

noncomputable section

namespace Papers.arxiv_1911_02956

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold Module Set

open TauCeti TauCeti.Manifold TopologicalSpace VectorField

open scoped ContDiff Manifold Topology

@[simp] theorem ofTangOpen_add {d : ℕ} {U : Opens (Euc d)} {q : U}
    (u v : TangentSpace (𝓡 d) q) : ofTangOpen (u + v) = ofTangOpen u + ofTangOpen v := rfl

end Papers.arxiv_1911_02956
end
end
