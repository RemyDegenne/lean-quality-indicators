public section

open scoped BigOperators

open Polynomial

namespace FiniteField

section CharacterOrthogonality

@[simp] theorem card_monoidHom_complex (M : Type*) [CommGroup M] [Fintype M] :
    Fintype.card (M →* ℂ) = Fintype.card M := by
  rw [Fintype.card_congr (mulCharEquivAddChar M).toEquiv, AddChar.card_eq, Fintype.card_additive]

end CharacterOrthogonality
end FiniteField
end
