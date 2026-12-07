@[expose] public section

open Filter Matrix MeasureTheory Metric Set Topology

open scoped Kronecker Matrix.Norms.Operator NNReal Topology

namespace Papers.arxiv_2309_14892

namespace DynamicalNetwork

section StructureAndSparsity

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

theorem vec_unknownEmbed (x : net.unknownEdges → ℂ) :
    Matrix.vec (net.unknownEmbed x) = net.unknownSelectionMatrix *ᵥ x := by
  ext ⟨j, i⟩
  simp only [Matrix.vec, unknownEmbed_apply, Matrix.mulVec, dotProduct,
    unknownSelectionMatrix_apply, ite_mul, one_mul, zero_mul]
  by_cases h : (j, i) ∈ net.unknownEdges
  · rw [Finset.sum_eq_single ⟨(j, i), h⟩]
    · simp [h]
    · intro α _ hne
      have hne' : (j, i) ≠ α.1 := fun heq ↦ hne (Subtype.ext heq.symm)
      simp [hne']
    · simp
  · simp only [h, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hne : (j, i) ≠ α.1 := fun heq ↦ h (heq ▸ α.2)
    simp [hne]

end StructureAndSparsity
end DynamicalNetwork
end Papers.arxiv_2309_14892
end
