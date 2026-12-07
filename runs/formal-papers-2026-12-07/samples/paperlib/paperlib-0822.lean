public section

open CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

namespace Algebra.ComoduleDualInterop

universe u v w x

section FiniteEquivalence

variable (R : Type u) [CommRing R]

variable (C : Type v) [AddCommGroup C] [Module R C] [Coalgebra R C]

variable [Module.Finite R C] [Module.Projective R C]

@[simp]
theorem finiteCoalgebra_comoduleEquivDualModule_functor :
    (finiteCoalgebra_comoduleEquivDualModule.{u, v, w} R C).functor =
      comoduleToDualModuleFunctor.{u, v, w} R C := rfl

end FiniteEquivalence
end Algebra.ComoduleDualInterop
end
