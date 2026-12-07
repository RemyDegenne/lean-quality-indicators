public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2505_08356

theorem satisfiesSinrConstraint_scale_inv {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (w : Fin M → Fin Nr → ℂ) (σ δ : Fin M → ℝ) {c : ℂ} (hc : c ≠ 0) :
    SatisfiesSinrConstraint γ H (dmaWeightMatrix (fun i l ↦ c * q i l))
        (fun m i ↦ c⁻¹ * w m i) σ δ ↔
      SatisfiesSinrConstraint γ H (dmaWeightMatrix q) w σ δ := by
  simp only [satisfiesSinrConstraint_iff]
  exact forall_congr' fun k ↦ by rw [userSinr_scale_inv (γ k) H q w (σ k) k hc]

end Papers.arxiv_2505_08356
end
