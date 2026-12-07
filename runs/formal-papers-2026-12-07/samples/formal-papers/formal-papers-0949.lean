public section

namespace Papers.arxiv_2408_11171

open Complex Filter LaplaceTransform MeasureTheory Set Topology

theorem neutral_dnwr_laplace_two_iter_convergence {a b μ c r d τ s₀ θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hμ : 0 < μ) (hτ : 0 ≤ τ) (hθ : θ = 1 / 2)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = h k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (e₂ (k + 1)))
    (he₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t)
    (hupd : ∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) 0) t) :
    (∀ k ≥ 1, ∀ t > 0, h k t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t > 0, e₁ k x t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t > 0, e₂ k x t = 0) := by
  obtain ⟨hh, he₁_s, he₂_s⟩ :=
    neutral_dnwr_laplace_scales ha hab hμ hτ he₁ he₁_trace he₂ he₂_flux hupd
  have hρ : 1 - 2 * θ = 0 := by rw [hθ, one_sub_two_mul_half]
  exact ⟨fun k hk t ht ↦ by rw [hh k t ht, hρ, zero_pow (by omega), zero_mul],
    succ_eq_zero_of_pow_mul hρ he₁_s, succ_eq_zero_of_pow_mul hρ he₂_s⟩

end Papers.arxiv_2408_11171
end
