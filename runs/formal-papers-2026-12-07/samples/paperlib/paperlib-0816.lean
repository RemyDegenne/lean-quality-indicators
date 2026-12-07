public section

open Semiring

open scoped commutatorElement

namespace Group

theorem upperCentralSeries_two_eq_top_iff {G : Type*} [Group G] :
    Subgroup.upperCentralSeries G 2 = ⊤ ↔ ∀ g h : G, g⁻¹ * h⁻¹ * g * h ∈ Subgroup.center G := by
  rw [Subgroup.eq_top_iff']
  simp only [Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.upperCentralSeries_one]
  constructor
  · intro h g h'
    have hcomm := h g⁻¹ h'⁻¹
    simpa [commutatorElement_def, mul_assoc] using hcomm
  · intro h g h'
    have hcomm := h g⁻¹ h'⁻¹
    simpa [commutatorElement_def, mul_assoc] using hcomm

end Group
end
