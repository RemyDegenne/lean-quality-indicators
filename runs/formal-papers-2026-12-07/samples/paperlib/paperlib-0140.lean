@[expose] public section

universe v₁ v₂ u v w w₁ w₂

namespace Standpoint

namespace Concept

section Signatures

variable {C R S : Type u}

@[simp, grind =] theorem sigSet_forallUniv (c : Concept C R S) :
    c.forallUniv.sigSet = c.sigSet := rfl

end Signatures
end Concept
end Standpoint
end
