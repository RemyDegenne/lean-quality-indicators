@[expose] public section

namespace BooleanFunction

open Finset

section PropP1AndNyberg

theorem involutive_nybergPerm {m : ℕ} (Φ : GaloisField 2 m ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    Function.Involutive (nybergPerm Φ) := fun y ↦ by simp [nybergPerm_apply]

end PropP1AndNyberg
end BooleanFunction
end
