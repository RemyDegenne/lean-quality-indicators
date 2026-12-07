@[expose] public section

open Finset Optimization

namespace Papers.arxiv_2604_23748

section IndicatorsAndSolutions

variable {V : Type*}

theorem IsFeasibleSolution.eq_of_mem_mem [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {S : Finset (FeasibleRoute I)} (hS : IsFeasibleSolution I S)
    {r₁ r₂ : FeasibleRoute I} (hr₁ : r₁ ∈ S) (hr₂ : r₂ ∈ S) {c : V}
    (hc₁ : c ∈ r₁.1.customers) (hc₂ : c ∈ r₂.1.customers) : r₁ = r₂ := by
  have hcI : c ∈ I.customers := r₁.2.mem_customers hc₁
  obtain ⟨r₀, _, hr₀uniq⟩ := hS.existsUnique_route hcI
  exact (hr₀uniq r₁ ⟨hr₁, hc₁⟩).trans (hr₀uniq r₂ ⟨hr₂, hc₂⟩).symm

end IndicatorsAndSolutions
end Papers.arxiv_2604_23748
end
