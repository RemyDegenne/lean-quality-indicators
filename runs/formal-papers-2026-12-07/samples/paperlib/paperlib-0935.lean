public section

namespace PaperLib

section TrivialInfiniteCyclicWitnesses

attribute [local instance high] TauCeti.trivialMulDistribMulAction

attribute [local instance] isCrossedModule_id_trivial_multiplicative_int

local instance instMonoidWhiteheadDerivMultiplicativeInt :
    Monoid (WhiteheadDeriv (Multiplicative ℤ) (Multiplicative ℤ)) :=
  WhiteheadDeriv.instMonoid (MonoidHom.id (Multiplicative ℤ))

theorem invSqDerivMultiplicativeInt_ne_one : invSqDerivMultiplicativeInt ≠ 1 := fun h ↦ by
  have h1 := congrArg Multiplicative.toAdd
    (DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ℤ)))
  simp at h1

end TrivialInfiniteCyclicWitnesses
end PaperLib
end
