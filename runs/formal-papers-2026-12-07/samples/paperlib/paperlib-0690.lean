public noncomputable section

open Polynomial TauCeti

open scoped LaurentPolynomial

namespace LieAlgebra

section IteratedOre

variable (R : Type*) [CommRing R] (u : R)

namespace DeformedSl2

@[simp, grind =] theorem sigmaE_C (a : R) :
    sigmaE R u (Polynomial.C a) = Polynomial.C a := Polynomial.aeval_C _ a

end DeformedSl2
end IteratedOre
end LieAlgebra
end
