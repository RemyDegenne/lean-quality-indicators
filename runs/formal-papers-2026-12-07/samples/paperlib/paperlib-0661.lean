@[expose] public section

open scoped DirectSum Pointwise

section AbelianClassification

variable {F A M : Type*} [Field F] [LieRing A] [LieAlgebra F A] [IsLieAbelian A]
  [AddCommGroup M] [Module F M] [LieRingModule A M] [LieModule F A M]

namespace LieDerivation

variable (F A M)

@[simp, grind =]
theorem abelianTwoLocalQuotientEquiv_symm_mk
    (H : HomogeneousMap F A (LieModule.maxTrivSubmodule F A M)) :
    (abelianTwoLocalQuotientEquiv F A M).symm (Submodule.Quotient.mk H) =
      Submodule.Quotient.mk
        ⟨homogToFunLinearMap F A M H, isTwoLocal_of_homogeneousMap_to_maxTriv H⟩ :=
  rfl

end LieDerivation
end AbelianClassification
end
