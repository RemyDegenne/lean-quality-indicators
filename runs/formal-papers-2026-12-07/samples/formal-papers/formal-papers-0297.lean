public section

open scoped Matrix

namespace Papers.arxiv_2212_13188

section WitnessThreeGaussian

theorem witnessThreeCross_gaussian :
    ∃ (e : Fin 3 → ℝ) (lMat Θ : Matrix (Fin 3) (Fin 3) ℝ) (α : ℝ),
      (∀ i, 0 < e i) ∧ (∀ i j, 0 ≤ lMat i j) ∧ (∀ i, lMat i i = 0) ∧
        Θ ≠ 0 ∧ (∀ i j, 0 ≤ Θ i j) ∧ (∀ i, ∑ j, Θ i j < 1) ∧
        α ∈ Set.Ioo 0 1 ∧
        let l := totalLiabilities lMat
        let P := relativeLiabilities lMat
        let pMax : Fin 3 → ℝ := ![1, 3 / 4, 2]
        let VMax : Fin 3 → ℝ := ![32 / 15, 0, 23 / 15]
        e 1 + (Pᵀ *ᵥ l) 1 + (Θᵀ *ᵥ equitySol e l P Θ l) 1 < l 1 ∧
          gaussianClearingPair 3 e l P Θ α = (pMax, VMax) ∧
          maximalClearingPair e l P Θ α α α = (pMax, VMax) ∧
          IsClearingPair e l P Θ α α α pMax VMax := by
  let l := totalLiabilities w3LiabMat
  let P := relativeLiabilities w3LiabMat
  let α : ℝ := 1 / 2
  have hαcc : α ∈ Set.Icc 0 1 := ⟨by norm_num [α], by norm_num [α]⟩
  let pMax : Fin 3 → ℝ := ![1, 3 / 4, 2]
  let VMax : Fin 3 → ℝ := ![32 / 15, 0, 23 / 15]
  have hΘsub : w3Cross.IsRowSubstochastic :=
    isRowSubstochastic_of_rowSum_lt_one w3Cross_nonneg w3Cross_rowSum_lt_one
  have hEig : ∀ v : Fin 3 → ℝ, w3Cross *ᵥ v = v → v = 0 :=
    no_eig_one_of_rowSum_lt_one w3Cross_nonneg w3Cross_rowSum_lt_one
  have hΘne : w3Cross ≠ 0 := fun h ↦ by
    have h02 := congrFun (congrFun h 0) 2
    simp [w3Cross] at h02
  have hdef1 : w3Cash 1 + (Pᵀ *ᵥ l) 1 + (w3Crossᵀ *ᵥ equitySol w3Cash l P w3Cross l) 1 < l 1 := by
    rw [w3Rel_transpose_mulVec, w3Cross_transpose_mulVec,
      show l = totalLiabilities w3LiabMat from rfl, w3TotalLiab_eq]
    norm_num [w3Cash]
  have hcpMax : IsClearingPair w3Cash l P w3Cross α α α pMax VMax := by
    rw [isClearingPair_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [pMax], fun i ↦ ?_⟩,
      fun i ↦ by fin_cases i <;> norm_num [VMax], fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · change pMax i ≤ totalLiabilities w3LiabMat i
      rw [w3TotalLiab_eq]; fin_cases i <;> norm_num [pMax]
    · rw [w3Rel_transpose_mulVec, w3Cross_transpose_mulVec]
      fin_cases i <;> norm_num [w3Cash, pMax, VMax]
    · rw [w3Rel_transpose_mulVec, w3Cross_transpose_mulVec,
        show l i = totalLiabilities w3LiabMat i from rfl, w3TotalLiab_eq]
      fin_cases i
      · left; norm_num [pMax]
      · right; norm_num [w3Cash, α, pMax, VMax]
      · left; norm_num [pMax]
    · rw [w3Rel_transpose_mulVec, w3Cross_transpose_mulVec,
        show l i = totalLiabilities w3LiabMat i from rfl, w3TotalLiab_eq]
      fin_cases i <;> norm_num [w3Cash, pMax, VMax]
  have hMax_eq : maximalClearingPair w3Cash l P w3Cross α α α = (pMax, VMax) := by
    have hgreat := isGreatest_clearingPairs w3Cash_nonneg w3TotalLiab_nonneg
      w3Rel_isRowSubstochastic.nonneg hΘsub hEig hαcc hαcc hαcc
    have hle1 : (pMax, VMax) ≤ maximalClearingPair w3Cash l P w3Cross α α α :=
      hgreat.2 (mem_clearingPairs_iff.mpr hcpMax)
    have hmax_mem : IsClearingPair w3Cash l P w3Cross α α α
        (maximalClearingPair w3Cash l P w3Cross α α α).1
        (maximalClearingPair w3Cash l P w3Cross α α α).2 :=
      mem_clearingPairs_iff.mp hgreat.1
    set q := (maximalClearingPair w3Cash l P w3Cross α α α).1
    set W := (maximalClearingPair w3Cash l P w3Cross α α α).2
    have hq_cp := isClearingPair_iff.mp hmax_mem
    have hq0_le : q 0 ≤ 1 := by
      have h := hq_cp.1.2 0
      rw [show l 0 = totalLiabilities w3LiabMat 0 from rfl, w3TotalLiab_eq] at h
      simpa using h
    have hq2_le : q 2 ≤ 2 := by
      have h := hq_cp.1.2 2
      rw [show l 2 = totalLiabilities w3LiabMat 2 from rfl, w3TotalLiab_eq] at h
      simpa using h
    have hq1_lt : q 1 < l 1 := by
      have hW_le : W ≤ equitySol w3Cash l P w3Cross l := by
        rw [eq_equitySol_of_isClearingPair hΘsub hEig hmax_mem]
        exact monotoneOn_equitySol_Icc w3Rel_isRowSubstochastic.nonneg hΘsub hEig
          hq_cp.1 ⟨w3TotalLiab_nonneg, le_rfl⟩ hq_cp.1.2
      have hx1_le : w3Cash 1 + (Pᵀ *ᵥ q) 1 + (w3Crossᵀ *ᵥ W) 1 ≤
          w3Cash 1 + (Pᵀ *ᵥ l) 1 + (w3Crossᵀ *ᵥ equitySol w3Cash l P w3Cross l) 1 := by
        have hP1 := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Pᵀ a b from fun a b ↦
          w3Rel_isRowSubstochastic.nonneg b a) hq_cp.1.2 1
        have hΘ1 := Matrix.mulVec_mono (show ∀ a b, 0 ≤ w3Crossᵀ a b from fun a b ↦
          w3Cross_nonneg b a) hW_le 1
        linarith
      exact (hq_cp.2.2.1 1).trans_lt (hx1_le.trans_lt hdef1)
    have hq1_le : q 1 ≤ 3 / 4 := by
      have hprio1 := (hq_cp.2.2.2.1 1).resolve_left hq1_lt.ne
      rw [w3Rel_transpose_mulVec, w3Cross_transpose_mulVec] at hprio1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, w3Cash, α, mul_zero, add_zero] at hprio1
      linarith
    have hq_le_pMax : q ≤ pMax := fun i ↦ by
      fin_cases i
      · simpa [pMax] using hq0_le
      · simpa [pMax] using hq1_le
      · simpa [pMax] using hq2_le
    have hq_eq : q = pMax := le_antisymm hq_le_pMax hle1.1
    have hW_eq : W = VMax := by
      have hV1 := eq_equitySol_of_isClearingPair hΘsub hEig hmax_mem
      have hV2 := eq_equitySol_of_isClearingPair hΘsub hEig hcpMax
      rw [hV1, hq_eq, ← hV2]
    exact Prod.ext hq_eq hW_eq
  have hGauss_eq : gaussianClearingPair 3 w3Cash l P w3Cross α = (pMax, VMax) :=
    (gaussianClearingPair_eq_maximalClearingPair 3 w3Cash_nonneg w3TotalLiab_nonneg
      w3Rel_isRowSubstochastic w3Cross_nonneg w3Cross_rowSum_lt_one hαcc).trans hMax_eq
  exact ⟨w3Cash, w3LiabMat, w3Cross, α,
    fun i ↦ by fin_cases i <;> norm_num [w3Cash],
    w3LiabMat_nonneg, w3LiabMat_diag_zero, hΘne,
    w3Cross_nonneg, w3Cross_rowSum_lt_one, ⟨by norm_num [α], by norm_num [α]⟩,
    hdef1, hGauss_eq, hMax_eq, hcpMax⟩

end WitnessThreeGaussian
end Papers.arxiv_2212_13188
end
