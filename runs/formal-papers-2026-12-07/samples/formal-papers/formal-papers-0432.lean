public section

open Filter Finset Matrix ProbabilityTheory

open scoped BigOperators Matrix

namespace Papers.arxiv_2408_09250

section DirectNonReorder

theorem isProbDist_directPiNP_of_pos {q r N_sat : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hN : 1 ≤ N_sat) {pi_q : Fin (q + r + 1) → ℝ} (hpi : ∀ i, 0 ≤ pi_q i)
    (hpos : 0 < directNonReorderDuration q r N_sat lam pi_q) :
    ProbabilityTheory.IsProbDist (directPiNP q r N_sat lam pi_q) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [directPiNP_apply]
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (directNonReorderUnnorm_nonneg q r N_sat hlam hN hpi i)
  · simp_rw [directPiNP_apply, ← Finset.mul_sum, ← directNonReorderDuration_def]
    exact inv_mul_cancel₀ hpos.ne'

end DirectNonReorder
end Papers.arxiv_2408_09250
end
