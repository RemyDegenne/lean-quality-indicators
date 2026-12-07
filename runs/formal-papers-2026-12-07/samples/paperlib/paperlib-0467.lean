public section

open Bundle MulOpposite Set Topology

open TauCeti (PrincipalBundle)

open TauCeti.PrincipalBundle (Equiv GlobalTrivialization division division_self
  division_smul_left division_smul_right smul_division globalTrivializationEquiv
  globalTrivializationEquiv_def)

namespace Bundle.PrincipalBundle

section AbelianGaugeGroup

variable {B G : Type*} [TopologicalSpace B] [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

theorem conjEquivariant_apply_eq_of_comm (τ : conjEquivariantSubgroup G P)
    (b : B) (p q : P b) :
    (τ : C(TotalSpace G P, G)) ⟨b, p⟩ = (τ : C(TotalSpace G P, G)) ⟨b, q⟩ := by
  have hτ := mem_conjEquivariantSubgroup_iff.mp τ.2 b p (division G p q)
  rw [← smul_division (G := G) p q, hτ, mul_comm (division G p q)⁻¹, mul_assoc, inv_mul_cancel,
    mul_one]

end AbelianGaugeGroup
end Bundle.PrincipalBundle
end
