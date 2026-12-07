@[expose] public section

noncomputable section

open Filter Set Topology

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix

namespace OperatorSpace

namespace ConcreteTRO

section Basic

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

@[simp] theorem toSubmodule_ofSpan (s : Set (H₁ →L[ℂ] H₂))
    (hs : ∀ {X Y Z : H₁ →L[ℂ] H₂}, X ∈ s → Y ∈ s → Z ∈ s →
      X.comp (Y.adjoint.comp Z) ∈ s) :
    (ofSpan s hs).toSubmodule = Submodule.span ℂ s := rfl

end Basic
end ConcreteTRO
end OperatorSpace
end
end
