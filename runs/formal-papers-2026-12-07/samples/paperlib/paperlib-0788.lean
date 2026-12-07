public section

namespace Real

theorem rat_add_rat_mul_sqrt_natCast_eq_zero_iff {d : ℕ} (hd : ¬ IsSquare d) {a b : ℚ} :
    (a : ℝ) + (b : ℝ) * √(d : ℝ) = 0 ↔ a = 0 ∧ b = 0 :=
  (_root_.irrational_sqrt_natCast_iff.mpr hd).ratCast_add_ratCast_mul_eq_zero_iff

end Real
end
