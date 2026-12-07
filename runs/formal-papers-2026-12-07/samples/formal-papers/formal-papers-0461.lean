public section

namespace Papers.arxiv_2103_13249

open Real

open Filter Finset

open scoped Topology

theorem estermannRemainder_eq_sum (N : ℕ) :
    estermannRemainder N =
      ∑ j ∈ Finset.range (N + 1),
        (1 / (2 * (j : ℝ) + 1)) *
          ∑ m ∈ Finset.Icc (N - j + 1) (N + j + 1), (-1 : ℝ) ^ m / (m : ℝ) := by
  have hmain := four_mul_leibniz_sq_sub_two_mul_oddSq N
  rw [sum_estermannInterval_eq] at hmain
  have hdouble : (∑ k ∈ Finset.range (N + 1),
      ((1 / (2 * ((-1 - (k : ℤ) : ℤ) : ℝ) + 1)) *
          (∑ m ∈ estermannInterval N, estermannKernel (-1 - (k : ℤ)) m) +
        (1 / (2 * ((k : ℤ) : ℝ) + 1)) *
          (∑ m ∈ estermannInterval N, estermannKernel (k : ℤ) m))) =
      -2 * ∑ j ∈ Finset.range (N + 1),
        (1 / (2 * (j : ℝ) + 1)) *
          ∑ m ∈ Finset.Icc (N - j + 1) (N + j + 1), (-1 : ℝ) ^ m / (m : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [sum_estermannKernel_neg_one_sub, sum_estermannKernel_natCast N j hj_le]
    have hden : 2 * ((-1 - (j : ℤ) : ℤ) : ℝ) + 1 = -(2 * (j : ℝ) + 1) := by push_cast; ring
    rw [hden, Int.cast_natCast, div_neg]; ring
  rw [hdouble] at hmain
  rw [estermannRemainder]; linarith

end Papers.arxiv_2103_13249
end
