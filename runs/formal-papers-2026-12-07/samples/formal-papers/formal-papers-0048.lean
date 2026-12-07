public section

namespace Papers.arxiv_2408_11211

section PsiContinuityAndCalculus

variable {m : ℕ}

theorem psi_eq_mul_of_linftyNorm_le (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) {t : ℝ}
    (ht : linftyNorm x ≤ t) :
    psi α x t = α * t := by
  have ht0 : 0 ≤ t := (linftyNorm_nonneg x).trans ht
  rw [psi_def]
  have hsum : (∑ k : Fin m, (sigmaClamp t (x k) - x k) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [sigmaClamp_sub_sq_eq ht0]
    split_ifs with htk
    · have heq : |x k| = t := le_antisymm ((abs_apply_le_linftyNorm x k).trans ht) htk
      rw [heq, sub_self, sq, mul_zero]
    · rfl
  rw [hsum, mul_zero, zero_add]

end PsiContinuityAndCalculus
end Papers.arxiv_2408_11211
end
