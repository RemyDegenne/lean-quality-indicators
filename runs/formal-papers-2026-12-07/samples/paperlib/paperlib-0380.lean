public section

open scoped NonUnitalAlgEquiv

namespace NonAssocAlg

section Witnesses

theorem isLocalAutomorphism_prodSwap {R : Type*} [CommRing R] :
    IsLocalAutomorphism (prodSwapNonUnitalAlgEquiv R).toLinearMap :=
  isLocalAutomorphism_toLinearMap (prodSwapNonUnitalAlgEquiv R)

end Witnesses
end NonAssocAlg
end
