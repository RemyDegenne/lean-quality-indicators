public section

namespace Papers.arxiv_2303_12713

theorem colRepVec_eq_sum_filter_sq {m n : ℕ} (hm : 0 < m) {M : Matrix (Fin m) (Fin n) ℝ}
    {k : Fin n → Fin (2 ^ (m - 1))} {p : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) (hM : ∀ i j, M i j = p j * truthTable m i (k j))
    (x : Fin (2 ^ (m - 1))) :
    colRepVec M x = ∑ j ∈ Finset.univ.filter (fun j ↦ k j = x), p j ^ 2 := by
  rw [colRepVec_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hkx : k j = x
  · simp only [hkx, ↓reduceIte]
    refine colRepVec_summand_eq_of_col hm M j x (hp j) ?_
    ext i
    simp [hM i j, hkx]
  · simp only [hkx, ↓reduceIte]
    refine colRepVec_summand_eq_zero M j x ?_
    rintro ⟨q, _, hcol⟩
    have hzero : truthTable m ⟨0, hm⟩ x = 1 := truthTable_row_zero (i := ⟨0, hm⟩) rfl x
    have hzero_k : truthTable m ⟨0, hm⟩ (k j) = 1 := truthTable_row_zero (i := ⟨0, hm⟩) rfl (k j)
    have h0 := congrFun hcol ⟨0, hm⟩
    simp only [hM ⟨0, hm⟩ j, hzero_k, Pi.smul_apply, smul_eq_mul, hzero, mul_one] at h0
    have hfun : (fun i ↦ truthTable m i (k j)) = (fun i ↦ truthTable m i x) := by
      ext i
      have hi := congrFun hcol i
      simp only [hM i j, ← h0, Pi.smul_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ (ne_of_gt (hp j)) hi
    exact hkx (truthTable_col_injective m hfun)

end Papers.arxiv_2303_12713
end
