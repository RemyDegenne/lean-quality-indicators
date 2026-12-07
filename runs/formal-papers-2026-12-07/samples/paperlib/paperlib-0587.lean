@[expose] public noncomputable section

namespace SetTheory

universe u

namespace PGame

@[simp, grind =] theorem add_lf_add_iff_right {x y : PGame.{u}} (z : PGame.{u}) :
    LF (x + z) (y + z) ↔ LF x y := by
  rw [lf_iff_not_ge, lf_iff_not_ge, add_le_add_iff_right]

end PGame
end SetTheory
end
