@[expose] public section

namespace Polynomial

open scoped BigOperators

section ListPolyEngine

theorem polySignVarTop_eq (cs : List (List ℚ)) :
    polySignVarTop cs = TauCeti.Sturm.signVariationsAtTop (cs.map ratListToPoly) := by
  rw [polySignVarTop, signListVar_eq, TauCeti.Sturm.signVariationsAtTop_def]
  apply List.signVariations_congr; rw [List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun p _ ↦ ?_
  dsimp only [Function.comp_apply]; rw [ratSign_eq_sign, leadingCoeff_ratListToPoly]
  cases SignType.sign ((polyTrim p).getLastD 0) <;> rfl

end ListPolyEngine
end Polynomial
end
