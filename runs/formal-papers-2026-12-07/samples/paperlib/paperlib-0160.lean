@[expose] public section

open scoped BigOperators

namespace ProbabilityTheory

section EnergyAndMarginals

namespace DiscreteFactorGraph

variable {V F : Type*} [Fintype V] [Fintype F] {α : V → Type*}

theorem minEnergy_le_energy [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (FG : DiscreteFactorGraph V F α) (x : ∀ i : V, α i) :
    FG.minEnergy ≤ FG.energy x := by
  classical
  rw [minEnergy_def]
  exact Finset.inf'_le FG.energy (Finset.mem_univ x)

end DiscreteFactorGraph
end EnergyAndMarginals
end ProbabilityTheory
end
