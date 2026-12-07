@[expose] public section

open scoped commutatorElement

namespace Subgroup

section TransversalNormalGeneration

variable {G : Type*} [Group G]

theorem normalClosure_invConjugates_eq_subgroupOf (H : Subgroup G) (R T : Set G)
    (hR : normalClosure R ≤ H) (hT : ∀ g : G, ∃ t ∈ T, ∃ h : H, t * (h : G) = g) :
    normalClosure {x : H | ∃ t ∈ T, ∃ r ∈ R, t⁻¹ * r * t = (x : G)} =
      (normalClosure R).subgroupOf H := by
  let T' : Set G := {u : G | u⁻¹ ∈ T}
  have hT' : ∀ g : G, ∃ h : H, ∃ u ∈ T', (h : G) * u = g := fun g ↦ by
    obtain ⟨t, ht, h, hth⟩ := hT g⁻¹
    refine ⟨h⁻¹, t⁻¹, by change (t⁻¹)⁻¹ ∈ T; rwa [inv_inv], ?_⟩
    calc
      ((h⁻¹ : H) : G) * t⁻¹ = (t * (h : G))⁻¹ := by rw [mul_inv_rev, coe_inv]
      _ = (g⁻¹)⁻¹ := congrArg Inv.inv hth
      _ = g := inv_inv g
  have hset : {x : H | ∃ t ∈ T, ∃ r ∈ R, t⁻¹ * r * t = (x : G)} =
      {x : H | ∃ u ∈ T', ∃ r ∈ R, u * r * u⁻¹ = (x : G)} := by
    ext x; refine ⟨fun ⟨t, ht, r, hr, htr⟩ ↦
      ⟨t⁻¹, by change (t⁻¹)⁻¹ ∈ T; rwa [inv_inv], r, hr, by rwa [inv_inv]⟩,
      fun ⟨u, hu, r, hr, hur⟩ ↦ ⟨u⁻¹, hu, r, hr, by rwa [inv_inv]⟩⟩
  rw [hset]
  exact normalClosure_conjugates_eq_subgroupOf H R T' hR hT'

end TransversalNormalGeneration
end Subgroup
end
