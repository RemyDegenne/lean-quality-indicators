public section

open scoped DirectSum TensorProduct

namespace Module

section CoproductsAndProducts

variable {R : Type*} [CommRing R]

variable (R) in
@[simp]
theorem supportDim_finsupp_of_nonempty (ι M : Type*) [Nonempty ι] [AddCommGroup M] [Module R M] :
    Module.supportDim R (ι →₀ M) = Module.supportDim R M := by
  rw [supportDim_finsupp, iSup_const]

end CoproductsAndProducts
end Module
end
