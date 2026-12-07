public section

open scoped Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section Witnesses

lemma cycleFourPart_def (x : Fin 4) :
    cycleFourPart x = ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩ := rfl

end Witnesses
end PaperLib.SimpleGraph
end
