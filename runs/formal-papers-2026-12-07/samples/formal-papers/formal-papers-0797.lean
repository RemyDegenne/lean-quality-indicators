@[expose] public section

namespace Papers.arxiv_2505_20735

open LeftNovikovRing LeftNovikovAlgebra

section BimoduleFromCompatible

variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

@[simp, grind =] theorem postCompatLhdRep_apply_val (circ lhd : A →ₗ[R] A →ₗ[R] A)
    (b : A) (x : BilinNovikov circ) : (postCompatLhdRep circ lhd b x).val = lhd x.val b := rfl

end BimoduleFromCompatible
end Papers.arxiv_2505_20735
end
