public section

namespace CoxeterSystem

section LeftParabolicDecomp

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem leftParabolicPart_def (J : Set B) (w : W) :
    cs.leftParabolicPart J w = w * cs.minimalCosetRep J w⁻¹ := (rfl)

end LeftParabolicDecomp
end CoxeterSystem
end
