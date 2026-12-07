public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set

open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2408_10785

theorem clhQuadCoeffA_pos {n : ℕ} {Ω : Type*} {S₀ μ σ κ : ℝ} (hS₀ : 0 < S₀) (hκ : 0 < κ)
    (lam : ℝ≥0) (F : Measure ℝ) {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ j ω, -1 < ξ j ω) (grid : TradingGrid n) (i : Fin n) (ω : Ω) :
    0 < clhQuadCoeffA S₀ μ σ κ lam F W N ξ grid i ω :=
  mul_pos (sq_pos_of_pos hκ) (condSecondMomentSpot_pos hS₀ μ σ lam F hξ _ _ ω)

end Papers.arxiv_2408_10785
end
end
