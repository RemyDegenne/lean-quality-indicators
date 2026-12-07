public section

namespace PaperLib

namespace Language

open Cslib.Language FreeMonoid

section Quotients

variable {α : Type*}

@[simp]
theorem mem_twoSidedQuotient (u v w : List α) (L : _root_.Language α) :
    w ∈ twoSidedQuotient u v L ↔ u ++ w ++ v ∈ L :=
  Iff.rfl

end Quotients
end Language
end PaperLib
end
