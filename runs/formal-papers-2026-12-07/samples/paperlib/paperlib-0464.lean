public section

open Function Relation

namespace Combinatorics.DigraphInterop

section QuiverAndSimpleGraphWalkBridge

universe u v

variable {V : Type u}

@[simp]
theorem isPath_simpleGraphWalkToArrowWalk_iff {G : SimpleGraph V} {s t : V} (w : G.Walk s t) :
    (simpleGraphWalkToArrowWalk w).IsPath ↔ w.IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def, SimpleGraph.Walk.isPath_def,
    vertices_simpleGraphWalkToArrowWalk]

end QuiverAndSimpleGraphWalkBridge
end Combinatorics.DigraphInterop
end
