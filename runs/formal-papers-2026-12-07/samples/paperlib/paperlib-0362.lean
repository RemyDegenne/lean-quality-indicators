@[expose] public section

open Finset MeasureTheory Polynomial

open scoped BigOperators Polynomial

namespace BSpline

section SimpleOpenKnotAPI

variable {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ}

theorem basis_eq_const_mul_right_sub_pow_on_Ioo (hk : Monotone k) {p q : ℕ} (hpq : p ≤ q)
    (hq : k q < k (q + 1)) :
    ∃ c > 0, ∀ x ∈ Set.Ioo (k q) (k (q + 1)), basis k p (q - p) x = c * (k (q + 1) - x) ^ p := by
  induction p with
  | zero => exact ⟨1, zero_lt_one, fun x hx ↦ by
      rw [Nat.sub_zero, basis_zero_apply, ite_eq_left ⟨hx.1.le, hx.2⟩, pow_zero, mul_one]⟩
  | succ p ih =>
    obtain ⟨c, hc_pos, hc⟩ := ih (Nat.le_of_succ_le hpq)
    have hlt : k (q - p) < k (q + 1) := (hk (by omega : q - p ≤ q)).trans_lt hq
    refine ⟨c / (k (q + 1) - k (q - p)), div_pos hc_pos (sub_pos.mpr hlt), fun x hx ↦ ?_⟩
    rw [basis_succ_apply, show q - (p + 1) + 1 = q - p by omega,
      show q - (p + 1) + p + 2 = q + 1 by omega,
      basis_eq_zero_of_le hk (by rw [show q - (p + 1) + p + 1 = q by omega]; exact hx.1.le),
      mul_zero, ite_self, zero_add, ite_eq_right (ne_of_gt hlt), hc x hx, pow_succ]; ring

end SimpleOpenKnotAPI
end BSpline
end
