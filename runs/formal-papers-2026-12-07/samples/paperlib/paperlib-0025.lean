noncomputable section

open CategoryTheory Limits

open scoped TensorProduct PowerSeries

universe u

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.IsLocalRing

section SubspaceHomeomorphism

variable (R : Type u) [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

public theorem isEmpty_specialFiber_iff :
    IsEmpty (TauCeti.specialFiber R toBase).left ↔ toBase ⁻¹' {closedPoint R} = ∅ := by
  rw [(specialFiberHomeomorphPreimage R toBase).toEquiv.isEmpty_congr, Set.isEmpty_coe_sort]

end SubspaceHomeomorphism
end PaperLib.AlgebraicGeometry
end
