public section

namespace TransposedNovikovPoisson

namespace Equiv

section API

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {dot₁ circ₁ : A →ₗ[R] A →ₗ[R] A} {dot₂ circ₂ : B →ₗ[R] B →ₗ[R] B}

@[simp]
theorem apply_symm_apply (e : Equiv dot₁ circ₁ dot₂ circ₂) (y : B) :
    e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

end API
end Equiv
end TransposedNovikovPoisson
end
