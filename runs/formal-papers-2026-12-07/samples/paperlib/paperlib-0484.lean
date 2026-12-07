@[expose] public section

open Finset Function Relation

namespace Digraph

section SinkComponents

variable {V : Type*}

theorem Iso.sinkSCCCarriers_image {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    (fun S : Set V ↦ φ '' S) '' D.sinkSCCCarriers = E.sinkSCCCarriers := by
  ext T; simp only [Set.mem_image]
  refine ⟨fun ⟨S, hS, hST⟩ ↦ hST ▸ iso_image_mem_sinkSCCCarriers φ hS,
    fun hT ↦ ⟨φ.symm '' T, iso_image_mem_sinkSCCCarriers φ.symm hT, ?_⟩⟩
  ext y; simp only [Set.mem_image]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzy⟩ ↦ by rw [← hzy, RelIso.apply_symm_apply]; exact hz,
    fun hy ↦ ⟨φ.symm y, ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩⟩

end SinkComponents
end Digraph
end
