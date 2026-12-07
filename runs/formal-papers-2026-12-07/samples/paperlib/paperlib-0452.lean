@[expose] public section

noncomputable section

namespace Derivation

namespace PseudoDifferentialOp

section Ring

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A] {D : Derivation k A A}

theorem C_injective : Function.Injective (C : A →+* PseudoDifferentialOp D) := fun a b h ↦ by
  have := congrArg (fun P : PseudoDifferentialOp D ↦ P.coeff 0) h
  simpa using this

end Ring
end PseudoDifferentialOp
end Derivation
end
end
