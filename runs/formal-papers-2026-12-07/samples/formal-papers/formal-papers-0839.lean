@[expose] public section

namespace Papers.arxiv_2502_10564

open scoped BigOperators Matrix

theorem exists_isClfLmiSolution (N d : ℕ) {ε σ : ℝ} (_hε : 0 < ε) (hσ : 0 < σ) :
    IsClfLmiSolution N d ε σ (lmiWitnessQ N d ε σ) (lmiWitnessY N d ε σ) := by
  have hQsymm : (lmiWitnessQ N d ε σ).IsSymm := isSymm_blockSymmMat _ _ _ _ _
  refine ⟨hQsymm, ?_, ?_⟩
  · have hLyapEq : -(stateMatA N d * lmiWitnessQ N d ε σ +
        lmiWitnessQ N d ε σ * (stateMatA N d)ᵀ + stateMatB N d * lmiWitnessY N d ε σ +
        (lmiWitnessY N d ε σ)ᵀ * (stateMatB N d)ᵀ + ε • lmiWitnessQ N d ε σ) = 0 := by
      ext (r | r) (s | s) <;>
        simp only [Matrix.neg_apply, Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, stateMatA_def,
          stateMatB_def, lmiWitnessQ_def, lmiWitnessY_def, blockSymmMat_def,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
          Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply,
          Matrix.zero_apply, smul_eq_mul, zero_mul, mul_zero] <;>
        by_cases hrs : r = s <;> simp [hrs, eq_comm] <;> ring
    rw [hLyapEq]; exact Matrix.PosSemidef.zero
  · have hLowEq : lmiWitnessQ N d ε σ - σ • (1 : Matrix (StateIdx N d) (StateIdx N d) ℝ) =
        blockSymmMat N d σ (-ε * σ) (σ * (1 + ε ^ 2)) := by
      ext (r | r) (s | s) <;>
        simp only [Matrix.sub_apply, lmiWitnessQ_def, blockSymmMat_def, Matrix.smul_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply, smul_eq_mul] <;>
        by_cases hrs : r = s <;> simp [hrs] <;> ring
    rw [hLowEq]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · simpa [Matrix.isHermitian_iff_isSymm] using
        isSymm_blockSymmMat N d σ (-ε * σ) (σ * (1 + ε ^ 2))
    · have hz : dotProduct (star z) (blockSymmMat N d σ (-ε * σ) (σ * (1 + ε ^ 2)) *ᵥ z) =
          σ * ∑ r : RelIdx N d,
            ((z (Sum.inl r) - ε * z (Sum.inr r)) ^ 2 + (z (Sum.inr r)) ^ 2) := by
        simp only [star_trivial, blockSymmMat_def, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        have hsum : ∀ r : RelIdx N d,
            z (Sum.inl r) * ((∑ x : RelIdx N d, (if r = x then 1 else 0) * σ * z (Sum.inl x)) +
                ∑ x : RelIdx N d, (if r = x then 1 else 0) * (-ε * σ) * z (Sum.inr x)) +
              z (Sum.inr r) * ((∑ x : RelIdx N d, (if r = x then 1 else 0) * (-ε * σ) *
                  z (Sum.inl x)) +
                ∑ x : RelIdx N d, (if r = x then 1 else 0) * (σ * (1 + ε ^ 2)) * z (Sum.inr x)) =
              σ * ((z (Sum.inl r) - ε * z (Sum.inr r)) ^ 2 + (z (Sum.inr r)) ^ 2) := by
          intro r
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr := hsum r
        simpa [mul_assoc, mul_left_comm, mul_comm] using hr
      rw [hz]
      exact mul_nonneg hσ.le (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

end Papers.arxiv_2502_10564
end
