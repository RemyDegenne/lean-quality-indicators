public section

namespace Papers.arxiv_0903_4440

open scoped Topology ContDiff

theorem gr2LHS_logD {Θ Θ_D : (Fin 4 → ℝ) → ℝ} {W S : Set (Fin 4 → ℝ)} (hW : IsOpen W)
    (hS : IsOpen S) (hpos : ∀ u ∈ W, 0 < u 1) (hmaps : ∀ u ∈ W, logDCoords u ∈ S)
    (hΘD : ContDiffOn ℝ 2 Θ_D S) (heq : ∀ u ∈ W, Θ u = Θ_D (logDCoords u))
    {p : Fin 4 → ℝ} (hp : p ∈ W) : gr2LHS Θ p = (p 1)⁻¹ * gr2LHS Θ_D (logDCoords p) := by
  obtain ⟨h0, h01, hne⟩ := logD_partials hW hS hpos hmaps hΘD heq hp
  rw [gr2LHS_def, gr2LHS_def, h0, hne (j := 0) (by decide) 0, h01, hne (j := 3) (by decide) 0,
    hne (j := 3) (by decide) 1, logDCoords_zero]
  simp only [Fin.reduceEq, ↓reduceIte, one_mul]; ring

end Papers.arxiv_0903_4440
end
