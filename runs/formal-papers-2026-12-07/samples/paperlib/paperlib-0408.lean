@[expose] public section

open Polynomial

open scoped Pointwise

namespace ZMod

section GridsAndPlanes

variable {M : ℕ}

@[simp, grind =]
theorem card_plane [NeZero M] {p α : ℕ} (h : p ^ α ∣ M) (x : ZMod M) :
    (plane p α x).card = M / p ^ α :=
  card_grid x h

end GridsAndPlanes
end ZMod
end
