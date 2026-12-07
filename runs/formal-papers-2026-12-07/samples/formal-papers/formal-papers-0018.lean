@[expose] public section

namespace Papers.arxiv_2207_02078

open Filter MeasureTheory ProbabilityTheory Set

open scoped ENNReal InnerProductSpace

section SubdiffHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem truncSubdiff_subset_subdiffOn {V : Submodule ℝ H} [CompleteSpace V] {F : H → ℝ}
    {x : H} (hx : x ∈ V) : truncSubdiff V F x ⊆ subdiffOn F (V : Set H) x :=
  fun _ hg' ↦ mem_subdiffOn_iff.mpr
    ⟨hx, fun _ hy ↦ by linarith [inner_truncSubdiff_le_sub hx hy hg']⟩

end SubdiffHilbert
end Papers.arxiv_2207_02078
end
