public section

namespace Papers.arxiv_2610_24667

theorem binetW_two_mul_sinh (τ : ℝ) (i : ℕ) (n : ℤ) :
    binetW (2 * Real.sinh τ) i n =
      if Even ((i : ℤ) + n) then 2 * Real.cosh ((n : ℝ) * τ) else 2 * Real.sinh ((n : ℝ) * τ) := by
  rw [binetW_def, domRoot_two_mul_sinh, ← exp_int_mul_real, ← exp_int_mul_real, Int.cast_neg,
    neg_mul]
  split_ifs with heven
  · rw [heven.neg_one_zpow, one_mul, Real.cosh_eq]; ring
  · rw [(Int.not_even_iff_odd.mp heven).neg_one_zpow, neg_one_mul, Real.sinh_eq]; ring

end Papers.arxiv_2610_24667
end
