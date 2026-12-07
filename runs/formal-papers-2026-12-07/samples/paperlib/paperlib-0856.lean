@[expose] public section

universe u v w

namespace LeftLeibnizDerivation

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

@[simp] theorem equivDerivationLieAlgebra_symm_apply
    (D : LeftLeibnizAlgebra.derivationLieAlgebra R L) (x : L) :
    (equivDerivationLieAlgebra.symm D) x = (D : Module.End R L) x :=
  rfl

end LeftLeibnizDerivation
end
