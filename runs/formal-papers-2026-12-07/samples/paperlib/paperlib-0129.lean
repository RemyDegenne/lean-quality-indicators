@[expose] public section

namespace SimpleGraph

open Finset

section Witnesses

theorem nontrivial_hypercubeGraph_iso_one :
    Nontrivial (hypercubeGraph 1 ≃g hypercubeGraph 1) := by
  refine ⟨⟨1, hypercubeGraphPermFlip 1 (fun _ ↦ true), fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun φ : hypercubeGraph 1 ≃g hypercubeGraph 1 ↦ φ (fun _ ↦ false) 0) h
  simp at h0

end Witnesses
end SimpleGraph
end
