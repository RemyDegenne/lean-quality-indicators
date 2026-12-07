public section

open scoped Pointwise

namespace AlgebraicGeometry.Parahoric

section BigCellChart

variable {G : Type*} [Group G]

@[simp, grind =] theorem localProductTriv_apply {B P U : Subgroup G} (hBP : B ≤ P)
    (hUP : U ⊓ P = ⊥) (g₀ : G) (u : U) (p : P) :
    (localProductTriv hBP hUP g₀ (u, (p : P ⧸ B.subgroupOf P))).1 =
      ((g₀ * (u : G) * (p : G) : G) : G ⧸ B) := by rfl

end BigCellChart
end AlgebraicGeometry.Parahoric
end
