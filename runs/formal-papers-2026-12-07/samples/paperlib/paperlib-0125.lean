public section

open Filter Function Metric Set TauCeti Topology

open scoped ComplexConjugate

namespace TauCeti.unitDiscAut

section BoundaryExtensionAndDerivatives

@[simp]
theorem unitDiscAutBoundaryPerm_inv (e : unitDiscAut) :
    unitDiscAutBoundaryPerm e⁻¹ = (unitDiscAutBoundaryPerm e)⁻¹ := by
  delta unitDiscAutBoundaryPerm; rfl

end BoundaryExtensionAndDerivatives
end TauCeti.unitDiscAut
end
