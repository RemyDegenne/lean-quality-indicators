@[expose] public section

namespace LieAlgebra.TwoCrossedModule

section HeisenbergSharpness

attribute [local instance 100] LieRing.ofAssociativeRing

@[simp, grind =] theorem abelianPairDotForm_apply (R : Type*) [CommRing R]
    (u v : AbelianLie (R × R)) :
    abelianPairDotForm R u v = u.val.1 * v.val.1 + u.val.2 * v.val.2 := rfl

end HeisenbergSharpness
end LieAlgebra.TwoCrossedModule
end
