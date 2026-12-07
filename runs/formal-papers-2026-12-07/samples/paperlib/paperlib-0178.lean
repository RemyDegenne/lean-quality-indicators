open Filter MeasureTheory Set

open scoped Topology Asymptotics

namespace Asymptotics

public theorem hasSum_neg_one_pow_mul_add_one_mul_pow {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ ((-1 : ℝ) ^ n * ((n : ℝ) + 1)) * r ^ n) ((1 + r) ^ (-2 : ℝ)) := by
  have hr' : ‖-r‖ < 1 := by rwa [norm_neg, Real.norm_eq_abs]
  have h_choose := hasSum_choose_mul_geometric_of_norm_lt_one (k := 1) hr'
  have h_eq : (1 : ℝ) / (1 - -r) ^ (1 + 1) = (1 + r) ^ (-2 : ℝ) := by
    have hpos : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
    rw [sub_neg_eq_add, show (1 + 1 : ℕ) = 2 by norm_num,
      show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
      one_div]
  rw [h_eq] at h_choose
  refine h_choose.congr_fun fun n ↦ ?_
  rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, neg_eq_neg_one_mul, mul_pow]
  ring

end Asymptotics
