@[expose] public section

attribute [instance] instDecidableEq

section BooleanSkeleton

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

theorem isBooleanElement_iff_pMul_self (e : M) :
    IsBooleanElement e ↔ pMul e e = e := by
  refine ⟨fun he ↦ ?_, fun h ↦ ?_⟩
  · have hn : pNegL e + pNegL e = pNegL e := he.pNegL
    rw [pMul_def, hn, pNegR_pNegL_eq]
  · have hn : IsBooleanElement (pNegR e) := by
      rw [isBooleanElement_iff, ← pNegR_pMul, h]
    have hnn := hn.pNegL
    rwa [pNegL_pNegR_eq] at hnn

end PseudoMVAlgebra
end BooleanSkeleton
end
