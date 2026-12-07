@[expose] public noncomputable section

namespace SetTheory

universe u

namespace PGame

@[simp, grind =] theorem add_lt_add_iff_left {x y : PGame.{u}} (z : PGame.{u}) :
    z + x < z + y ↔ x < y := by
  rw [lt_iff_le_and_lf, lt_iff_le_and_lf, add_le_add_iff_left, add_lf_add_iff_left]

end PGame
end SetTheory
end
