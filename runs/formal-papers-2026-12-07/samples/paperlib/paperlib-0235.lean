@[expose] public section

open CategoryTheory CategoryTheory.Limits Filter Function Set Topology

universe u v w

namespace TopologicalSpace

namespace SubsetSelection

namespace Completion

section Basic

variable {X : Type u} [TopologicalSpace X] [T0Space X]

@[simp, grind =] lemma unit_carrier (H : SubsetSelection.{u}) (x : X) :
    (unit H x).carrier = closure ({x} : Set X) := rfl

end Basic
end Completion
end SubsetSelection
end TopologicalSpace
end
