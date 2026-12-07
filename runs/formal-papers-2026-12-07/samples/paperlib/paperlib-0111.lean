public section

open scoped nonZeroDivisors

namespace Submodule

section CommSemiring

variable {R M P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid P] [Module R P]

theorem saturationBy_mono {N₁ N₂ : Submodule R M} {S : Submonoid R} (h : N₁ ≤ N₂) :
    N₁.saturationBy S ≤ N₂.saturationBy S :=
  fun _ ⟨s, hs, hm⟩ ↦ ⟨s, hs, h hm⟩

end CommSemiring
end Submodule
end
