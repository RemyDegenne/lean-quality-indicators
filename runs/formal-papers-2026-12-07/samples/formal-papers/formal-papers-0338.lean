@[expose] public section

open scoped BigOperators Matrix

open ProbabilityTheory

namespace Papers.arxiv_2210_07922

@[simp, grind =] theorem mem_simplexLattice_iff {q m : ℕ} {x : ↥(stdSimplexSet q)} :
    x ∈ simplexLattice q m ↔
      0 < m ∧ ∀ i : Fin q, ∃ k : ℕ, k ≤ m ∧ x.1 i = (k : ℝ) / (m : ℝ) := Iff.rfl

end Papers.arxiv_2210_07922
end
