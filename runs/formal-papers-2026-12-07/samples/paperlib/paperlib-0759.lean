public section

namespace MonoidHom

section OpAction

variable {M T : Type*} [MulOneClass M] [MulOneClass T]

@[simp, grind =] theorem opAction_apply (ψ : M →* Monoid.End T) (m : M) (x : Tᵐᵒᵖ) :
    ψ.opAction m x = MulOpposite.op (ψ m x.unop) := (rfl)

end OpAction
end MonoidHom
end
