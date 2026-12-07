public section

open Filter Topology

namespace PadicInt

section FermatQuotient

variable {p : ℕ} [hp : Fact p.Prime]

@[simp, grind =]
theorem fermatQuotient_one : fermatQuotient (1 : ℤ_[p]ˣ) = 0 := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ_[p]) ≠ 0)
  rw [mul_fermatQuotient, Units.val_one, one_pow, sub_self, mul_zero]

end FermatQuotient
end PadicInt
end
