@[expose] public section

open scoped Matrix

open AssociationScheme

section NumericalSelfDuality

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A} {E : I → Matrix X X ℂ}

namespace IsAssociationScheme.IsPrimitiveIdempotentBasis

@[simp, grind =] lemma isNumericallySelfDual_iff {E : I → Matrix X X ℂ}
    (hE : hA.IsPrimitiveIdempotentBasis i₀ E) :
    hE.IsNumericallySelfDual ↔
      ∀ h i j : I, (intersectionNumber A i j h : ℂ) = kreinParam E i j h := Iff.rfl

end IsAssociationScheme.IsPrimitiveIdempotentBasis
end NumericalSelfDuality
end
