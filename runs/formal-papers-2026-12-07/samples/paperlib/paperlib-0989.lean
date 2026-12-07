public section

open Filter Set Topology

open scoped InnerProductSpace ComplexConjugate Pointwise

namespace OperatorAlgebra

namespace OStarAlgebra

section AlgebraStructure

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

variable (A : OStarAlgebra D)

@[simp, norm_cast]
theorem coe_smul (c : ℂ) (a : A) :
    ((c • a : A) : Module.End ℂ D) = c • (a : Module.End ℂ D) := by rfl

end AlgebraStructure
end OStarAlgebra
end OperatorAlgebra
end
