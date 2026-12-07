public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset

open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2606_13234

section TrajectoryBounds

lemma oneJumpIter_append_right {d m : ℕ} (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ h : ℝ) {K₁ K₂ a₁ a₂' : ℕ} (ha₁ : a₁ < 2 * K₁) (_ha₂' : a₂' < 2 * K₂)
    (s₁ s₂ : ℝ) (Z : PhaseSpace d) (p₀ : PhaseSpace d)
    (j₁ : Fin K₁ → Fin m) (j₂ : Fin K₂ → Fin m) :
    ∀ r ≤ K₂,
      oneJumpIter (potSeq U j₂) φ h a₂' s₂ Z.2
          (oneJumpIter (potSeq U j₁) φ h a₁ s₁ Z.1 p₀ K₁) r =
        ebeIter (U ∘ Fin.addCases j₁ j₂) φ h a₁ (2 * K₁ + a₂') s₁ s₂ Z p₀ (K₁ + r) := by
  intro r hr; induction r with
  | zero =>
    rw [Nat.add_zero, oneJumpIter]
    exact oneJumpIter_append_left U φ h ha₁ (Nat.le_add_right _ _) s₁ s₂ Z p₀ j₁ j₂ K₁ le_rfl
  | succ r ih =>
    have hr2 : r < K₂ := hr; have hrK : K₁ + r < K₁ + K₂ := by omega
    rw [show K₁ + (r + 1) = (K₁ + r) + 1 by omega, ebeIter_succ_lt (hk := hrK),
      ← ih (by omega), oneJumpIter]
    have hpot : potSeq U j₂ r = (U ∘ Fin.addCases j₁ j₂) ⟨K₁ + r, hrK⟩ := by
      simp only [potSeq, hr2, ↓reduceDIte, Function.comp_apply]
      rw [show (⟨K₁ + r, hrK⟩ : Fin (K₁ + K₂)) = Fin.natAdd K₁ ⟨r, hr2⟩ from rfl,
        Fin.addCases_right]
    rw [hpot, eHalfStep_def, eHalfStep_def]
    simp only [sebesStep10, sebesStep01, sebesStep00, sebesHalf1, sebesHalf0]
    split_ifs <;> first | rfl | omega

end TrajectoryBounds
end Papers.arxiv_2606_13234
end
end
