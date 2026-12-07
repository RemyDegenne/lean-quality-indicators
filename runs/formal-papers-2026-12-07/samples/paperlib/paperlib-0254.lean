public section

open Filter Topology

namespace PaperLib.MeasureTheory

namespace SymmetricCantorSet

section CantorTree

lemma intervalRight_injective (C : SymmetricCantorSet) (n : ℕ) :
    Function.Injective (C.intervalRight n) := by
  intro w₁ w₂ h
  exact toLex_inj.mp ((C.intervalRight_strictMono_lex n).injective h)

end CantorTree
end SymmetricCantorSet
end PaperLib.MeasureTheory
end
