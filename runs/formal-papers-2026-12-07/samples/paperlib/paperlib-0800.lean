@[expose] public section

universe u v w

namespace Quiver

section FocalCycle

@[simp]
theorem FocalCycleQuiver.equivVertex_inner {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (i : Fin N) :
    FocalCycleQuiver.equivVertex hN k (FocalCycleQuiver.inner i) = .inner i :=
  rfl

end FocalCycle
end Quiver
end
