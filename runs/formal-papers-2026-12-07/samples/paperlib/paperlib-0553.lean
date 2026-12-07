@[expose] public section

open Filter Set

open scoped NNReal ENNReal Topology

section PseudoMetricChain

variable {I X : Type*} [PseudoMetricSpace X]

@[simp, grind =]
theorem discreteChainDiam_apply {m : ℕ} (γ : I → X) (t : Fin (m + 1) → I) :
    discreteChainDiam γ t = dist (γ (t 0)) (γ (t (Fin.last m))) := rfl

end PseudoMetricChain
end
