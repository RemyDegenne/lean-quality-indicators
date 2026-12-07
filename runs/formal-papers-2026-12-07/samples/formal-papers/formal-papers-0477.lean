public section

noncomputable section

namespace Papers.arxiv_2508_05760

open Matrix

open scoped Matrix Kronecker Matrix.Norms.Elementwise

section DirectedSpreadTheorem

theorem realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg_of_norm_eq_one
    {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j : Fin n, 0 ≤ A i j) (hnorm : ‖A‖ = 1) :
    A.realSpectralSpread = 2 * (n : ℝ) / Real.sqrt 3 ↔
      ∃ (h3 : 3 ∣ n) (σ : Equiv.Perm (Fin n)),
        A = σ.permMatrix ℝ *
          Matrix.reindex
            ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
            ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
            (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin (n / 3) ↦ (1 : ℝ))) *
          (σ.permMatrix ℝ)ᵀ := by
  refine ⟨fun heq ↦ ?_, fun ⟨h3, σ, hA_eq⟩ ↦ ?_⟩
  · have hsym : A.IsSymm := by
      by_contra hnsym
      obtain ⟨B, hB_mem, hlt⟩ := exists_symmUnitNonnegSet_gt_of_not_isSymm hnn hnorm.le hnsym
      rw [mem_symmUnitNonnegSet_iff] at hB_mem
      have hB_le :=
        PaperLib.Matrix.IsSymm.realSpectralSpread_le_two_mul_card_div_sqrt_three
          hB_mem.1 hB_mem.2.1
      rw [Fintype.card_fin, hB_mem.2.2, mul_one] at hB_le; linarith
    open PaperLib.Matrix in
    exact (IsSymm.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_norm_eq_one
      hn hsym hnn hnorm).mp heq
  · have hsym : A.IsSymm := by
      rw [hA_eq, permMatrix_conj_eq_submatrix_self]
      ext i j; simp [breenBlockThree_def, loopedSplitMatrix_apply, or_comm]
    open PaperLib.Matrix in
    exact (IsSymm.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_norm_eq_one
      hn hsym hnn hnorm).mpr ⟨h3, σ, hA_eq⟩

end DirectedSpreadTheorem
end Papers.arxiv_2508_05760
end
end
