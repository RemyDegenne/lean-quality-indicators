public section

open scoped NumberField TensorProduct

namespace AlgebraicGeometry.RMRosatiSerreTate

section TwistsAndReductions

namespace FrobTwistMod

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {N : Type*} [AddCommGroup N] [Module k N]

@[simp, grind =] theorem map_toMod {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (f : N₁ →ₗ[k] N₂) (x : FrobTwistMod p k N₁) :
    (map f x).toMod = f x.toMod := by rw [map]; rfl

end FrobTwistMod
end TwistsAndReductions
end AlgebraicGeometry.RMRosatiSerreTate
end
