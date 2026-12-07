@[expose] public section

open scoped Matrix InnerProductSpace

namespace Matrix

section SimonciniSzyldBounds

open scoped Matrix.Norms.L2Operator in
theorem sum_opNorm_mul_abs_le_and_sq_le_of_augResNorm {m n k : ℕ} (hk : 0 < k)
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} (hM : M.IsRectUpperHessenberg)
    (β : ℝ) {lam ε : ℝ} (hlam : lam ≠ 0)
    (E : Fin k → Matrix (Fin m) (Fin n) ℝ) (s_pre : (j : Fin k) → EuclideanSpace ℝ (Fin (j : ℕ)))
    (haug : ∀ j : Fin k,
      let M_j := M.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)
      0 < augResNorm M_j β lam (s_pre j))
    (hE : ∀ j : Fin k,
      let M_j := M.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)
      ‖E j‖ ≤ (Real.sqrt (Mᵀ * M + (lam ^ 2 : ℝ) • 1).minSingularValue / (k : ℝ)) *
        (ε / augResNorm M_j β lam (s_pre j))) :
    let s := hybridIlsqrCoeff M β lam
    (∑ j : Fin k, ‖E j‖ * |s j| ≤ ε) ∧
      (∑ j : Fin k, ‖E j‖ ^ 2 * |s j| ^ 2 ≤ ε ^ 2 / (k : ℝ)) := by
  intro s; set σ := Real.sqrt (Mᵀ * M + (lam ^ 2 : ℝ) • 1).minSingularValue
  have hσ : 0 < σ := Real.sqrt_pos.mpr (minSingularValue_gram_add_sq_pos hk M hlam)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hterm (j : Fin k) : ‖E j‖ * |s j| ≤ ε / (k : ℝ) := by
    set ρj := augResNorm
      (M.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le))
      β lam (s_pre j)
    have hρj : 0 < ρj := haug j
    have h1 : ‖E j‖ * (σ * |s j|) ≤ ‖E j‖ * ρj :=
      mul_le_mul_of_nonneg_left
        (sqrt_minSingularValue_gram_mul_abs_le_augResNorm hM β hlam j (s_pre j))
        (norm_nonneg (E j))
    have h2 : ‖E j‖ * ρj ≤ (σ / (k : ℝ)) * ε :=
      (mul_le_mul_of_nonneg_right (hE j) hρj.le).trans_eq
        (by rw [mul_assoc, div_mul_cancel₀ ε hρj.ne'])
    refine le_of_mul_le_mul_left (a := σ) ?_ hσ
    calc σ * (‖E j‖ * |s j|) = ‖E j‖ * (σ * |s j|) := by ring
      _ ≤ (σ / (k : ℝ)) * ε := h1.trans h2
      _ = σ * (ε / (k : ℝ)) := by ring
  refine ⟨(Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
      (by simp [mul_div_cancel₀ ε hk_pos.ne']), ?_⟩
  have hsq (j : Fin k) : ‖E j‖ ^ 2 * |s j| ^ 2 ≤ ε ^ 2 / (k : ℝ) ^ 2 := by
    calc ‖E j‖ ^ 2 * |s j| ^ 2 = (‖E j‖ * |s j|) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ (ε / (k : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (hterm j) 2
      _ = ε ^ 2 / (k : ℝ) ^ 2 := div_pow _ _ 2
  refine (Finset.sum_le_sum fun j _ ↦ hsq j).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'; field_simp

end SimonciniSzyldBounds
end Matrix
end
