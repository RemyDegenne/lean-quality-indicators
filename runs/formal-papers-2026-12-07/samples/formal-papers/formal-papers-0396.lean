public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_03706

section BellmanExpQOperator

variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

theorem bellmanExpVFixedPoint_le_bellmanOptVFixedPoint [Nonempty A] {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    bellmanExpVFixedPoint P r hγ₀ hγ₁ π ≤ bellmanOptVFixedPoint P r hγ₀ hγ₁ := by
  rw [bellmanExpVFixedPoint_def, bellmanOptVFixedPoint_def]
  exact ProbabilityTheory.randPolicyValue_le_optValue P r hγ₀ hγ₁ π

end BellmanExpQOperator
end Papers.arxiv_2410_03706
end
end
