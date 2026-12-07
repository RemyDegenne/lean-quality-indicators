public section

noncomputable section

open _root_.MeasureTheory Filter Function Set

open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise

namespace PaperLib.MeasureTheory

section Conjecture

theorem lcafugledeConjecture_def.{u} :
    LCAFugledeConjecture.{u} =
      ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
        [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G],
        LCAFugledeConjectureAt G := by
  rfl

end Conjecture
end PaperLib.MeasureTheory
end
end
