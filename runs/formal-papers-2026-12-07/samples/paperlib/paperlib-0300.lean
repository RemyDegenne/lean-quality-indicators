@[expose] public section

open scoped Quandles TensorProduct

open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace weightProj_of_mem weightProj_of_mem_of_ne
  mem_weightSpace)

namespace NicholsAlgebra

open scoped YDNichols

section RadfordCoinvariants

variable {K G M₁ M₂ : Type*} [Field K] [Group G]

variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]

variable [IsScalarTower K (MonoidAlgebra K G) M₁] [TauCeti.Comodule K (MonoidAlgebra K G) M₁]

variable [YetterDrinfeldModule K G M₁]

variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]

variable [IsScalarTower K (MonoidAlgebra K G) M₂] [TauCeti.Comodule K (MonoidAlgebra K G) M₂]

variable [YetterDrinfeldModule K G M₂]

@[simp] theorem ydRadfordEquiv_tmul (r : (ydCoinv K G M₁ M₂).toSubmodule)
    (u : YDNicholsAlgebra K G M₁) :
    ydRadfordEquiv K G M₁ M₂ (r ⊗ₜ[K] u) = r.1 * ydInlAlg K G M₁ M₂ u := by
  simp [ydRadfordEquiv]

end RadfordCoinvariants
end NicholsAlgebra
end
