public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_08114

@[simp]
lemma tscOptimalPMF_apply_le {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) {D : ℝ} (hD₁ : 1 ≤ D)
    (hD₂ : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹) {m : Fin (N ^ K)} (hm : N ≤ m.1) :
    (tscOptimalPMF N K hN hK D hD₁ hD₂ m).toReal =
      ((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ) := by
  rw [tscOptimalPMF_def, toReal_twoLevelPMF_of_le (by omega) (lt_pow_of_two_le hN hK) (by omega)
    hD₁ hD₂ hm, twoLevelHighProb_def]

end Papers.arxiv_2105_08114
end
end
