public section

namespace PaperLib.SetTheory.CantorIdeal

section CantorDescriptivePredicates

@[simp, grind =]
theorem isCantorBorel_iff {ℱ : Set (Set ℕ)} :
    IsCantorBorel ℱ ↔ MeasurableSet (charSeqEquiv ℕ '' ℱ) := by rfl

end CantorDescriptivePredicates
end PaperLib.SetTheory.CantorIdeal
end
