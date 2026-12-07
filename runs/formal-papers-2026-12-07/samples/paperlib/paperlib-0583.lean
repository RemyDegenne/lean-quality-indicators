public section

namespace PaperLib

universe u v w

namespace BiHomDialgebra

section IdealAndQuotient

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

namespace Ideal

variable {H : BiHomDialgebra R D}

theorem vdash_mem_left (I : Ideal H) {a : D} (x : D) (ha : a ∈ I) :
    H.vdash a x ∈ I := I.vdash_mem_left' x ha

end Ideal
end IdealAndQuotient
end BiHomDialgebra
end PaperLib
end
