@[expose] public section

namespace Papers.arxiv_2510_01794

open Matrix

section DeadbeatPolicySection

theorem isDeadbeatGainSeq_of_pow_add_mul_eq_zero {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K_ti : Matrix m n ℝ) (M : ℕ)
    (hnilp : (A + B * K_ti) ^ M = 0) :
    IsDeadbeatGainSeq A B M (fun j : Fin M ↦ K_ti * (A + B * K_ti) ^ j.1) := by
  rw [isDeadbeatGainSeq_iff]
  have htel := pow_sub_pow_eq_sum (A + B * K_ti) A M
  rw [hnilp, zero_sub, add_sub_cancel_left] at htel
  rw [htel, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mul_assoc]

end DeadbeatPolicySection
end Papers.arxiv_2510_01794
end
