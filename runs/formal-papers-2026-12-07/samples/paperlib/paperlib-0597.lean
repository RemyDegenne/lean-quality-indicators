public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset Function

open scoped BigOperators

section RestrictGraphDef

variable {U : Type*}

@[simp] theorem restrictGraph_adj (H : SimpleGraph U) (A : Finset U) (x y : U) :
    (restrictGraph H A).Adj x y ↔ x ∈ A ∧ y ∈ A ∧ H.Adj x y := Iff.rfl

end RestrictGraphDef
end PaperLib.SimpleGraph
end
