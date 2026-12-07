public section

namespace PaperLib

universe u v w

namespace BiHomDialgebra

section Prod

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

variable {D' : Type w} [AddCommGroup D'] [Module R D']

@[simp, grind =] theorem fst_apply (H₁ : BiHomDialgebra R D) (H₂ : BiHomDialgebra R D')
    (x : D × D') : fst H₁ H₂ x = x.1 := rfl

end Prod
end BiHomDialgebra
end PaperLib
end
