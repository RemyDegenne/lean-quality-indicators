@[expose] public section

open PaperLib

open scoped BigOperators

namespace Papers.arxiv_1811_06510

section Encoding1ProofStepDiscrepancy

theorem lemma_encoding1_proof_S_counterexample :
    ∃ (n : ℕ) (β lam κ : ℝ) (B : Finset (Fin n → ℤ)) (hBne : B.Nonempty),
      1 / (n : ℝ) < lam ∧ lam ≤ 1 ∧ 3 * lam ≤ β ∧
      0 < κ ∧ κ < 1 / 2 ∧ 1 / Real.logb 2 (1 / κ) ≤ 1 / 2 ∧
      InformationTheory.binEntropyBase2 (1 / Real.logb 2 (1 / κ)) = lam ∧
      B ⊆ pmOneFinset n ∧ (B.card : ℝ) = (2 : ℝ) ^ (β * (n : ℝ)) ∧
      ∃ y₀ ∈ B,
        ((goodJ (uniformFinsetPMF B hBne) κ y₀).card : ℝ) ≤ (n : ℝ) * (β - 3 * lam) ∧
        let S := Finset.univ.filter fun j : Fin n ↦
          condMinProb (uniformFinsetPMF B hBne) j y₀ < κ
        (n : ℝ) / Real.logb 2 (1 / κ) < (S.card : ℝ) ∧
        κ ^ S.card < (2 : ℝ) ^ (-(n : ℝ)) := by
  classical
  let lam : ℝ := 23 / 72
  let β : ℝ := 23 / 24
  obtain ⟨κ, _, hκ0, hκ4, hκ_half, _, _, _, hp1, hHκ, _⟩ :=
    exists_kappa_tau_of_lambda (lam := lam) (by norm_num [lam]) (by norm_num [lam])
  let p : ℝ := 1 / Real.logb 2 (1 / κ)
  have hp_pos : 0 < p := by
    have hinv : 1 < 1 / κ := (one_lt_div hκ0).mpr (by linarith)
    have hlogκ_pos : 0 < Real.logb 2 (1 / κ) := Real.logb_pos (by norm_num) hinv
    exact div_pos one_pos hlogκ_pos
  have hp_gt : (1 / 22 : ℝ) < p := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_gt : 2 / 3 < Real.log 2 := by
      have hexp : Real.exp (2 / 3 : ℝ) < 2 := by
        have hb := Real.exp_bound' (x := (2 / 3 : ℝ)) (by norm_num) (by norm_num) (n := 4)
          (by norm_num)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero] at hb
        norm_num at hb
        linarith
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    have hbin22 : InformationTheory.binEntropyBase2 (1 / 22) < lam := by
      rw [InformationTheory.binEntropyBase2_def,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp only [Real.negMulLog_def]
      have h22 : -(1 / 22 : ℝ) * Real.log (1 / 22) + -(1 - 1 / 22) * Real.log (1 - 1 / 22) =
          (1 / 22 : ℝ) * Real.log 22 + (21 / 22 : ℝ) * Real.log (22 / 21) := by
        have hl1 : Real.log (1 / 22 : ℝ) = -Real.log 22 := by
          rw [one_div, Real.log_inv]
        have hl2 : Real.log (1 - 1 / 22 : ℝ) = -Real.log (22 / 21) := by
          rw [show (1 - 1 / 22 : ℝ) = (22 / 21 : ℝ)⁻¹ by norm_num, Real.log_inv]
        rw [hl1, hl2]
        ring
      have hl22 : Real.log (22 : ℝ) < 5 * Real.log 2 := by
        have hlt : Real.log (22 : ℝ) < Real.log (32 : ℝ) :=
          Real.log_lt_log (by norm_num) (by norm_num)
        have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
          rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
          ring
        exact hlt.trans_eq h32
      have hl21 : Real.log (22 / 21 : ℝ) ≤ 1 / 21 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 22 / 21)
        linarith
      rw [h22, div_lt_iff₀ hlog2_pos]
      have hnum : (1 / 22 : ℝ) * Real.log 22 + (21 / 22 : ℝ) * Real.log (22 / 21) <
          (5 / 22 : ℝ) * Real.log 2 + 1 / 22 := by
        nlinarith
      have hrhs : (5 / 22 : ℝ) * Real.log 2 + 1 / 22 < lam * Real.log 2 := by
        dsimp [lam]
        nlinarith
      exact hnum.trans hrhs
    have hlt_bin : Real.binEntropy (1 / 22) < Real.binEntropy p := by
      have hHp : InformationTheory.binEntropyBase2 (1 / 22) < InformationTheory.binEntropyBase2 p :=
        hHκ.symm ▸ hbin22
      rw [InformationTheory.binEntropyBase2_def, InformationTheory.binEntropyBase2_def] at hHp
      exact (div_lt_div_iff_of_pos_right hlog2_pos).mp hHp
    by_contra hnot
    have hle : p ≤ 1 / 22 := le_of_not_gt hnot
    have hp_half : p ≤ 2⁻¹ := by
      dsimp [p]
      linarith [hp1]
    have hmono := Real.binEntropy_strictMonoOn.monotoneOn
      ⟨hp_pos.le, hp_half⟩ (by norm_num : (1 / 22 : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹) hle
    linarith
  have hκ_gt : (2 : ℝ) ^ (-(22 : ℝ)) < κ := by
    have hlogκ_lt : Real.logb 2 (1 / κ) < 22 := by
      have h1 : 1 / p < 22 := (div_lt_iff₀ hp_pos).mpr (by linarith)
      simpa [p, one_div_one_div] using h1
    have hrpow := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hlogκ_lt
    rw [Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hκ0)] at hrpow
    have hinv := inv_strictAnti₀ (one_div_pos.mpr hκ0) hrpow
    rwa [← Real.rpow_neg (by norm_num), one_div, inv_inv] at hinv
  have h23_lt_κ : (2 : ℝ) ^ (-((24 - 1 : ℕ) : ℝ)) < κ := by
    have h23_22 : (2 : ℝ) ^ (-((24 - 1 : ℕ) : ℝ)) < (2 : ℝ) ^ (-(22 : ℝ)) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr (by norm_num)
    exact h23_22.trans hκ_gt
  obtain ⟨B, hBne, hBsub, hBcard, y₀, hy₀_mem, hJ_empty, hS_univ⟩ :=
    encoding1_counterexample_witness 24 (by decide) hκ0 h23_lt_κ
  have hBpow : (B.card : ℝ) = (2 : ℝ) ^ (β * ((24 : ℕ) : ℝ)) := by
    rw [hBcard]
    have hexp : β * ((24 : ℕ) : ℝ) = (23 : ℝ) := by dsimp [β]; norm_num
    rw [hexp]
    norm_num
  refine ⟨24, β, lam, κ, B, hBne, by norm_num [lam], by norm_num [lam], by norm_num [β, lam],
    hκ0, hκ_half, hp1, hHκ, hBsub, hBpow, y₀, hy₀_mem, ?_, ?_, ?_⟩
  · rw [hJ_empty, Finset.card_empty, Nat.cast_zero]
    dsimp [β, lam]
    norm_num
  · rw [hS_univ, Finset.card_univ, Fintype.card_fin]
    have hlog_ge : 2 ≤ Real.logb 2 (1 / κ) := by
      have h1 : 1 / (1 / 2 : ℝ) ≤ 1 / p := by
        rw [one_div_one_div]
        exact (le_div_iff₀ hp_pos).mpr (by linarith)
      simpa [p, one_div_one_div] using h1
    have hdiv_le : (24 : ℝ) / Real.logb 2 (1 / κ) ≤ 12 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · rw [hS_univ, Finset.card_univ, Fintype.card_fin]
    have hpow_lt : κ ^ 24 < (1 / 2 : ℝ) ^ 24 :=
      pow_lt_pow_left₀ hκ_half hκ0.le (by norm_num)
    have h2eq : (1 / 2 : ℝ) ^ 24 = (2 : ℝ) ^ (-((24 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by norm_num)]
      norm_num
    exact hpow_lt.trans_eq h2eq

end Encoding1ProofStepDiscrepancy
end Papers.arxiv_1811_06510
end
