@[expose] public section

namespace Papers.arxiv_2609_21053

open Matrix

open scoped Matrix Matrix.Norms.L2Operator

section UpperTriangularPredicates

@[grind =]
theorem isNonnegDiagUpperTriangular_diagonal_iff {d : ℕ} {v : Fin d → ℝ} :
    IsNonnegDiagUpperTriangular (diagonal v) ↔ ∀ i : Fin d, 0 ≤ v i :=
  ⟨fun h i ↦ by simpa using h.2 i,
    fun hv ↦ ⟨blockTriangular_diagonal v, fun i ↦ by simpa using hv i⟩⟩

end UpperTriangularPredicates
end Papers.arxiv_2609_21053
end
