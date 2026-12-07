public section

open scoped TensorProduct

namespace LieModule

open TauCeti.UniversalEnvelopingAlgebra

universe u v w x

section CharModule

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

namespace CharModule

variable {R L} (χ : LieAlgebra.LieCharacter R L)

@[simp]
theorem ofChar_neg (x : CharModule R L χ) : ofChar (-x) = -ofChar x := (rfl)

end CharModule
end CharModule
end LieModule
end
