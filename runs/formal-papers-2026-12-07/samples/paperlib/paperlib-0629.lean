public section

open Finset

namespace SimpleGraph

section Defs

namespace PartiteRep

variable {W : Type*} {H : SimpleGraph W} {k n : ℕ}

theorem isBot_iff {rep : PartiteRep H k n} {w : W} :
    rep.IsBot w ↔ #(rep.toCopy w) = k - 1 := Iff.rfl

end PartiteRep
end Defs
end SimpleGraph
end
