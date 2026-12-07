public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section DezaBEqK

variable {V : Type*}

theorem isModularPartition_neighborSetoid (G : SimpleGraph V) :
    G.IsModularPartition
      (fun c : Quotient (neighborSetoid G) ↦ {u : V | Quotient.mk (neighborSetoid G) u = c}) := by
  rw [isModularPartition_iff]
  refine ⟨fun c ↦ Quotient.inductionOn c fun u ↦ ⟨u, rfl⟩,
    fun c₁ c₂ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂), ?_, ?_⟩
  · ext u; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨Quotient.mk (neighborSetoid G) u, rfl⟩
  · intro c; rw [isModule_iff]; intro x _ u v hu hv
    have heq : G.neighborSet u = G.neighborSet v :=
      neighborSetoid_iff.mp (Quotient.exact (hu.trans hv.symm))
    rw [G.adj_comm x u, G.adj_comm x v, ← mem_neighborSet, ← mem_neighborSet, heq]

end DezaBEqK
end PaperLib.SimpleGraph
end
