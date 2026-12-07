@[expose] public section

open scoped Finset

namespace Nat

@[simp]
theorem splitBase_pow_mul {m x : ℕ} (hm : 2 ≤ m) :
    m ^ (splitBase m x).1 * (splitBase m x).2 = x := by
  induction x using Nat.strongRecOn with | ind x ih =>
  by_cases h : 2 ≤ m ∧ 0 < x ∧ m ∣ x
  · have hxlt : x / m < x := Nat.div_lt_self h.2.1 hm
    rw [splitBase_of_dvd hm h.2.1 h.2.2, pow_succ', mul_assoc, ih (x / m) hxlt]
    exact Nat.mul_div_cancel' h.2.2
  · rw [splitBase_of_not h, pow_zero, one_mul]

end Nat
end
