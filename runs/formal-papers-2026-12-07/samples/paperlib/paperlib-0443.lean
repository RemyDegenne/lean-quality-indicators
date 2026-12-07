@[expose] public section

namespace HomAlgebra

section HomLie

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

theorem homJacobi_def (bracket : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    HomJacobi bracket α = ∀ x y z : A,
      bracket (bracket x y) (α z) + bracket (bracket z x) (α y) +
        bracket (bracket y z) (α x) = 0 := rfl

end HomLie
end HomAlgebra
end
