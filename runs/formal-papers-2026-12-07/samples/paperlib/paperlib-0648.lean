public section

namespace LieSuperalgebra

open Superalgebra

section Witnesses

variable (R : Type*) [CommRing R]

@[simp, grind =] theorem stdSymplecticForm_apply (x y : R × R) :
    stdSymplecticForm R x y = x.1 * y.2 - x.2 * y.1 := by rfl

end Witnesses
end LieSuperalgebra
end
