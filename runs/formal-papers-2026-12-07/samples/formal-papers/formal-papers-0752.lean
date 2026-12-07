public section

namespace Papers.arxiv_2204_08942

open Matrix

open scoped BigOperators

section NonVacuity

theorem twoRegular_extremal_real_witness :
    let M₁ := circulantBlockDiag ℝ (fun _ ↦ 2) (fun i : Fin 2 ↦ if i = 0 then 4 else 2)
    let M₂ := circulantBlockDiag ℝ (fun _ ↦ 2) (fun i : Fin 2 ↦ if i = 0 then 4 else 3)
    let M := circulantBlockDiag ℝ (fun _ : Fin 2 ↦ 2) (fun _ ↦ 4)
    M₁.zoComplement.binaryRank = 5 ∧
      M₂.zoComplement.binaryRank = 7 ∧
      M.IsZeroOneRegular 2 ∧
      M.binaryRank = 8 ∧
      M.zoComplement.binaryRank = 7 ∧
      IsLeast {b : ℕ | ∃ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℝ),
        N.IsZeroOneRegular 2 ∧ N.binaryRank = 8 ∧ N.zoComplement.binaryRank = b} 7 := by
  intro M₁ M₂ M
  have hM₁ : M₁.zoComplement.binaryRank = 5 := by
    have heq := binaryRank_zoComplement_circulantBlockDiag_two_of_even (R := ℝ)
      (n := fun i : Fin 2 ↦ if i = 0 then 4 else 2)
      (fun i ↦ by fin_cases i <;> decide)
      (fun i ↦ by fin_cases i <;> decide)
      ⟨0, by decide⟩
    exact heq.trans (by decide)
  have hM₂ : M₂.zoComplement.binaryRank = 7 := by
    have heq := binaryRank_zoComplement_circulantBlockDiag_two_of_odd (R := ℝ)
      (n := fun i : Fin 2 ↦ if i = 0 then 4 else 3)
      (fun i ↦ by fin_cases i <;> decide)
      (by decide)
      (by decide)
    exact heq.trans (by decide)
  have hM_reg : M.IsZeroOneRegular 2 :=
    isZeroOneRegular_circulantBlockDiag_const (fun _ ↦ by decide)
  have hne : ¬ (∑ _ : Fin 2, (4 : ℕ) = 2 ∧ M = Matrix.of fun _ _ ↦ 1) :=
    fun h ↦ absurd h.1 (by decide)
  obtain ⟨hM_bin_raw, hM_comp_mem⟩ :=
    binaryRank_and_zoComplement_circulantBlockDiag_two (R := ℝ) (n := fun _ : Fin 2 ↦ 4)
      (fun _ ↦ by decide) hne
  have hM_bin : M.binaryRank = 8 := hM_bin_raw.trans (by decide)
  have hM_comp_ub : M.zoComplement.binaryRank ≤ 7 := by
    change M.zoComplement.binaryRank ∈
      ({(∑ _ : Fin 2, (4 : ℕ)) - (Finset.univ.filter fun _ : Fin 2 ↦ Even 4).card,
        (∑ _ : Fin 2, (4 : ℕ)) - (Finset.univ.filter fun _ : Fin 2 ↦ Even 4).card + 1} :
        Set ℕ) at hM_comp_mem
    have hsum8 : ∑ _ : Fin 2, (4 : ℕ) = 8 := by decide
    have hev2 : (Finset.univ.filter fun _ : Fin 2 ↦ Even 4).card = 2 := by decide
    rw [hsum8, hev2] at hM_comp_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM_comp_mem
    omega
  have hM_comp_lb : 7 ≤ M.zoComplement.binaryRank := by
    have hlb := ceil_three_mul_div_four_add_one_le_binaryRank_zoComplement
      (by decide : 4 ≤ 8) hM_reg hM_bin
    have h7 : ⌈(3 * ((8 : ℕ) : ℝ)) / 4⌉₊ + 1 = 7 := by norm_num
    rwa [h7] at hlb
  have hleast : IsLeast {b : ℕ | ∃ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℝ),
      N.IsZeroOneRegular 2 ∧ N.binaryRank = 8 ∧ N.zoComplement.binaryRank = b} 7 := by
    have hl := isLeast_binaryRank_zoComplement_of_isZeroOneRegular_two ℝ (r := 8) (by decide)
    have h7 : ⌈(3 * ((8 : ℕ) : ℝ)) / 4⌉₊ + 1 = 7 := by norm_num
    rwa [h7] at hl
  exact ⟨hM₁, hM₂, hM_reg, hM_bin, le_antisymm hM_comp_ub hM_comp_lb, hleast⟩

end NonVacuity
end Papers.arxiv_2204_08942
end
