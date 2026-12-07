@[expose] public section

namespace NumberTheory

section CommSemiring

section SelfDual

variable {R V D : Type*} {Hloc : V → Type*}
  [CommSemiring R] [AddCommMonoid D] [Module R D]
  [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]

namespace LinearSelmerStructure

theorem isLagrangian_iff_areDualSelmer {B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} :
    F.IsLagrangian B ↔ AreDualSelmer B F F :=
  Iff.rfl

end LinearSelmerStructure
end SelfDual
end CommSemiring
end NumberTheory
end
