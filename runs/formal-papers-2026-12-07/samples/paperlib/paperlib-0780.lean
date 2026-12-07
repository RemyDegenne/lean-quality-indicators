public section

open Filter Set

open scoped Topology Pointwise InnerProductSpace

namespace Matrix

section RankSets

section ImplicitDim

variable {m n : Type*} [Fintype n]

theorem isOpen_inter_lowRankSet_of_mem_fixedRankSet [Finite m] {s : ℕ} {X : Matrix m n ℝ}
    (hX : X ∈ fixedRankSet m n s) :
    ∃ U : Set (Matrix m n ℝ), IsOpen U ∧ X ∈ U ∧ U ∩ lowRankSet m n s = fixedRankSet m n s := by
  refine ⟨{Y | s ≤ Y.rank}, isOpen_setOf_le_rank s, (mem_fixedRankSet_iff.mp hX).symm.le, ?_⟩
  ext Y; simp only [mem_inter_iff, mem_ofPred_eq, mem_lowRankSet_iff, mem_fixedRankSet_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.symm.le, h.le⟩⟩

end ImplicitDim
end RankSets
end Matrix
end
