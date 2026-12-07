public section

noncomputable section

open scoped Real InnerProductSpace BigOperators

open Finset

namespace Papers.arxiv_2104_11895

lemma approxDualMaximizer_def {d n m : ℕ} [NeZero d] (r : ℕ) (lambda0 : ℝ)
    (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (θ : NetParams d m) (ψ : Fin d → ℝ) :
    approxDualMaximizer r lambda0 ℓ φ x y θ ψ =
      let v₀ := Classical.choose ((approxUnitBallGrid d r n lambda0 ψ).exists_max_image
        (dualCorr ℓ φ x y θ ψ) (approxUnitBallGrid_nonempty d r n lambda0 ψ))
      if v₀ = 0 then EuclideanSpace.single 0 1 else ‖v₀‖⁻¹ • v₀ := by rw [approxDualMaximizer]

end Papers.arxiv_2104_11895
end
end
