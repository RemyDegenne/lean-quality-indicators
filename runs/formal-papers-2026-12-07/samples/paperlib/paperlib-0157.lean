@[expose] public section

open MeasureTheory

open scoped BigOperators ENNReal NNReal

namespace SequenceSpace

theorem eLpNorm_finConvENNReal_le {n : ℕ} {p : Fin n → ℝ≥0∞} (hp : ∀ i, 1 ≤ p i)
    {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hpow : q.toReal⁻¹ ≤ (∑ i, (p i).toReal⁻¹) - ((n : ℝ) - 1))
    (a : Fin n → ℤ → ℝ≥0∞) :
    eLpNorm (finConvENNReal a) q Measure.count ≤ ∏ i, eLpNorm (a i) (p i) Measure.count := by
  induction n generalizing q with
  | zero =>
    rw [finConvENNReal_zero, Fin.prod_univ_zero, eLpNorm_deltaENNReal (zero_lt_one.trans_le hq).ne']
  | succ n ih =>
    rw [finConvENNReal_succ, Fin.prod_univ_succ]
    set S_tail : ℝ := (∑ i : Fin n, (p i.succ).toReal⁻¹) - ((n : ℝ) - 1)
    have hinv_le : ∀ i : Fin (n + 1), (p i).toReal⁻¹ ≤ 1 := fun i ↦ by
      rcases eq_or_ne (p i) ∞ with htop | hntop
      · simp [htop]
      · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hntop (hp i))
    have hsum_tail_le : ∑ i : Fin n, (p i.succ).toReal⁻¹ ≤ (n : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ hinv_le i.succ).trans (by simp)
    have hS_le : S_tail ≤ 1 := by dsimp [S_tail]; linarith
    have hsum_succ : ∑ i : Fin (n + 1), (p i).toReal⁻¹ =
        (p 0).toReal⁻¹ + ∑ i : Fin n, (p i.succ).toReal⁻¹ :=
      Fin.sum_univ_succ (fun i ↦ (p i).toReal⁻¹)
    have hS_ge_q : q.toReal⁻¹ ≤ S_tail := by
      dsimp [S_tail]; push_cast at hpow; linarith [hsum_succ, hinv_le 0]
    have hS_nonneg : 0 ≤ S_tail := (inv_nonneg.mpr (@ENNReal.toReal_nonneg q)).trans hS_ge_q
    set r : ℝ≥0∞ := if S_tail = 0 then ∞ else ENNReal.ofReal S_tail⁻¹
    have hr_ge1 : 1 ≤ r := by
      dsimp [r]; split_ifs with hS0
      · exact le_top
      · rw [ENNReal.one_le_ofReal]
        exact (one_le_inv₀ (lt_of_le_of_ne hS_nonneg (Ne.symm hS0))).mpr hS_le
    have hr_inv : r.toReal⁻¹ = S_tail := by
      dsimp [r]; split_ifs with hS0
      · simp [hS0]
      · rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (lt_of_le_of_ne hS_nonneg (Ne.symm hS0)).le),
          inv_inv]
    have hbi : q.toReal⁻¹ ≤ (p 0).toReal⁻¹ + r.toReal⁻¹ - 1 := by
      dsimp [S_tail] at hr_inv; push_cast at hpow; linarith [hsum_succ, hr_inv]
    have hstep := eLpNorm_discreteConvENNReal_le (hp 0) hr_ge1 hq hbi (a 0)
      (finConvENNReal fun i ↦ a i.succ)
    have htail := ih (fun i ↦ hp i.succ) hr_ge1 (by rw [hr_inv]) (fun i ↦ a i.succ)
    exact hstep.trans (mul_le_mul' le_rfl htail)

end SequenceSpace
end
