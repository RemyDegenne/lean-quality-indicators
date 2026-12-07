public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators

open Polynomial

theorem discreteAppellF2₁_theta_rec_b₂_add_c₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    b₂ * c₂ * discreteAppellF2₁ a b₁ (b₂ + 1) c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y -
      discreteShiftTheta₂ c₂ k₂ (discreteShiftTheta₂ b₂ k₂
        (fun u₁ u₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ (c₂ + 1) u₁ u₂ k₁ k₂ x y))
        (t₁ : ℂ) (t₂ : ℂ) = 0 := by
  simp only [dLinOp_op2 _ k₁ k₂]
  exact theta_combine_flip b₂ 0 1 c₂ 0 1 b₂ c₂ hk₁ hk₂
    (rel_b₂_add hk₁ hk₂) (rel_c₂_add hk₁ hk₂ hc₂)

end Papers.arxiv_2401_06501
end
end
