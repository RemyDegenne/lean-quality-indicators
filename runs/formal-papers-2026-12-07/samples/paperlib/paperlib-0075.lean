@[expose] public section

namespace AlgebraicGeometry.BrillNoetherModuli

open scoped BigOperators

namespace BasisH

variable {g : ℕ}

@[simp] lemma mulCoeff_f_e_e (a b c : Fin g) :
    mulCoeff (BasisH.f a) (BasisH.e b) (BasisH.e c) = 0 := rfl

end BasisH
end AlgebraicGeometry.BrillNoetherModuli
end
