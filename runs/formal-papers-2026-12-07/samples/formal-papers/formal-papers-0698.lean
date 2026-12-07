public section

open scoped TensorProduct

namespace Papers.arxiv_1606_04253

section SmoothabilityAndEval

variable (k : Type*) [Field k]

theorem cwInvMat₂_mul_cwMat₂ (q : ℕ) : cwInvMat₂ k q * cwMat₂ k q = 1 := by
  have hX := RatFunc.X_ne_zero (K := k); have hU := cwU_ne_zero k q
  have hU' : (1 - RatFunc.X * (q : RatFunc k) : RatFunc k) ≠ 0 := by rwa [mul_comm]
  ext r c; rw [Matrix.mul_apply, cwRowSum_eq, Matrix.one_apply]; refine cwCol_cases ?_ ?_ ?_ r
  · refine cwCol_cases (by simp) (fun j ↦ ?_) (by simp) c
    rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp) (by simp)]; simp
  · intro i; refine cwCol_cases (by
      simp only [cwInvMat₂_cw1_castSucc, cwMat₂_apply_cw0, mul_one, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, cwInvMat₂_cw1_penult, cwInvMat₂_cw1_last, add_zero, cw1_ne_cw0]
      field_simp [hX, hU, hU']; ring) (fun j ↦ by
      rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [hl]) (by simp)]
      simp only [cwInvMat₂_cw1_castSucc, cwMat₂_castSucc_cw1, ↓reduceIte, cwInvMat₂_cw1_penult,
        cwMat₂_penult_cw1, cwInvMat₂_cw1_last, cwMat₂_last_cw1, mul_zero, add_zero, cw1_inj]
      split_ifs <;> field_simp [hX, hU, hU'] <;> ring) (by
      simp only [cwInvMat₂_cw1_castSucc, cwMat₂_castSucc_cw2, Finset.sum_add_distrib,
        ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, cwInvMat₂_cw1_penult, cwMat₂_penult_cw2,
        cwInvMat₂_cw1_last, cwMat₂_last_cw2, mul_zero, add_zero, cw1_ne_cw2]
      field_simp [hX, hU, hU']; ring) c
  · refine cwCol_cases (by simp only [cwInvMat₂_cw2_castSucc, cwMat₂_apply_cw0, mul_one,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, cwInvMat₂_cw2_penult, cwInvMat₂_cw2_last,
      cw2_ne_cw0, ↓reduceIte]; field_simp [hX, hU, hU']; ring) (fun j ↦ by
      rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [hl]) (by simp)]
      simp only [cwInvMat₂_cw2_castSucc, cwMat₂_castSucc_cw1, ↓reduceIte, cwInvMat₂_cw2_penult,
        cwMat₂_penult_cw1, cwInvMat₂_cw2_last, cwMat₂_last_cw1, mul_zero, add_zero, cw2_ne_cw1]
      field_simp [hX, hU, hU']; ring) (by
      simp only [cwInvMat₂_cw2_castSucc, cwMat₂_castSucc_cw2, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, cwInvMat₂_cw2_penult, cwMat₂_penult_cw2, cwInvMat₂_cw2_last,
        cwMat₂_last_cw2, mul_zero, add_zero, ↓reduceIte]; field_simp [hX, hU, hU']; ring) c

end SmoothabilityAndEval
end Papers.arxiv_1606_04253
end
