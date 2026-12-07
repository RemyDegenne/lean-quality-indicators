public section

open scoped Finset Matrix

namespace Papers.arxiv_2610_20087

section PartitionAndBalance

theorem mul_add_one_le_nnzr_of_satisfiesBSpan {n k s : ℕ}
    {B : Matrix (Fin n) (Fin k) ℝ} (hB : SatisfiesBSpan B s) :
    k * (s + 1) ≤ nnzr B := by
  rw [nnzr_eq_sum_hammingNorm_transpose]
  calc
    k * (s + 1) = ∑ _l : Fin k, (s + 1) := by simp
    _ ≤ ∑ l : Fin k, hammingNorm (Bᵀ l) :=
      Finset.sum_le_sum fun l _ ↦ add_one_le_hammingNorm_transpose_of_satisfiesBSpan hB l

end PartitionAndBalance
end Papers.arxiv_2610_20087
end
