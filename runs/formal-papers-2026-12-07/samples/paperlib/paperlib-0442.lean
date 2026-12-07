@[expose] public section

open scoped TensorProduct PiCountable

open Topology

namespace ExtendedTensorAlgebra

section WordCoordinates

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

@[simp, grind =] lemma wordBasisTensor_nil (b : Module.Basis ι R M) :
    wordBasisTensor b [] = (TensorPower.gOne (R := R) (M := M)).one := by
  rw [wordBasisTensor_def, TensorPower.gOne_def]
  exact congrArg (PiTensorProduct.tprod R) (funext fun r ↦ Fin.elim0 r)

end WordCoordinates
end ExtendedTensorAlgebra
end
