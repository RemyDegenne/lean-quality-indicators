public section

open scoped ContDiff Manifold Matrix

namespace PaperLib.Matrix

open _root_.Matrix

section SimplexSet

theorem mem_unitSimplexColSet_iff_exists_mem_unitColNormSet_hadamard {r n : Type*} [Fintype r]
    {H : Matrix r n ℝ} : H ∈ unitSimplexColSet r n ↔ ∃ A ∈ unitColNormSet r n, H = A ⊙ A := by
  refine ⟨fun hH ↦ ?_, fun ⟨A, hA, hH_eq⟩ ↦ hH_eq ▸ hadamard_self_mem_unitSimplexColSet hA⟩
  obtain ⟨A, hA, -, hH_eq⟩ := exists_nonneg_mem_unitColNormSet_hadamard_of_mem_unitSimplexColSet hH
  exact ⟨A, hA, hH_eq⟩

end SimplexSet
end PaperLib.Matrix
end
