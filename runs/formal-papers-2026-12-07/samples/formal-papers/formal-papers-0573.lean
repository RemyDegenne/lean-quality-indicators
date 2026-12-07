public section

noncomputable section

open MeasureTheory

open scoped BigOperators

namespace Papers.arxiv_2011_15086

theorem classicalTrapezoidal_error_bound_exists_const {p : ℝ} :
    ∃ C > 0, ∀ {d : ℕ} (g g' : ℝ → EuclideanSpace ℝ (Fin d)) {T σ : ℝ},
      HasFracSobolevReg g g' T σ p → ∀ {N : ℕ}, 0 < N →
      ‖exactIntegral g T - classicalTrapezoidal g T N‖ ≤
        C * T ^ (1 - 1 / p) * gridStep T N ^ σ * fracSobolevNorm g g' T σ p := by
  refine ⟨3, by norm_num, ?_⟩
  intro d g g' T σ hreg N hN
  exact classicalTrapezoidal_error_bound hreg hN

end Papers.arxiv_2011_15086
end
end
