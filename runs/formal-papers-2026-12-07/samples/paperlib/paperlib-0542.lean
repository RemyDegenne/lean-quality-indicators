public section

open scoped Polynomial

namespace PaperLib.RingHom

section IsRigid

variable {R : Type*} [Ring R]

@[grind =]
theorem isRigid_iff (σ : R →+* R) : IsRigid σ ↔ ∀ a : R, a * σ a = 0 → a = 0 :=
  Iff.rfl

end IsRigid
end PaperLib.RingHom
end
