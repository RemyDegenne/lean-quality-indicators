@[expose] public section

open scoped BigOperators

namespace FiniteFieldRestriction

section DotProdSemiring

variable {F : Type*} [CommSemiring F] {m : ℕ}

@[simp] theorem dotProd_smul_left (a : F) (x y : Fin m → F) :
    dotProd (a • x) y = a * dotProd x y := by
  simp only [dotProd, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

end DotProdSemiring
end FiniteFieldRestriction
end
