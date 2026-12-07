public section

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

namespace PolynomialAffine

section CommRing

variable {K : Type u} [CommRing K]

@[simp, grind =] theorem fst_neg (x : PolynomialAffine K) : (-x).fst = -x.fst := (rfl)

end CommRing
end PolynomialAffine
end LieAlgebra
end
