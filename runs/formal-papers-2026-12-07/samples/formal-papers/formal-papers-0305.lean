public section

open Filter MeasureTheory Set intervalIntegral

open scoped ContDiff InnerProductSpace Interval Laplacian Topology

namespace Papers.arxiv_2103_12172

theorem cartRightDerivs_eq_iteratedDeriv {v f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (k : ℂ) (X y : ℝ) (hv : ContDiff ℝ 4 v)
    (hpde : helmholtzPdeOp k v =ᶠ[𝓝 (point2D X y)] f) :
    let ξ₀ : ℝ → ℂ := fun t ↦ v (point2D X t)
    let ξ₁ : ℝ → ℂ := fun t ↦ normalDeriv v e₁ (point2D X t)
    iteratedDeriv 0 (fun ρ : ℝ ↦ v (point2D (X + ρ) y)) 0 = cartRightDeriv0 ξ₀ y ∧
      iteratedDeriv 1 (fun ρ : ℝ ↦ v (point2D (X + ρ) y)) 0 = cartRightDeriv1 ξ₁ y ∧
      iteratedDeriv 2 (fun ρ : ℝ ↦ v (point2D (X + ρ) y)) 0 = cartRightDeriv2 k f X ξ₀ y ∧
      iteratedDeriv 3 (fun ρ : ℝ ↦ v (point2D (X + ρ) y)) 0 = cartRightDeriv3 k f X ξ₁ y ∧
      iteratedDeriv 4 (fun ρ : ℝ ↦ v (point2D (X + ρ) y)) 0 = cartRightDeriv4 k f X ξ₀ y := by
  have hpde' : helmholtzPdeOp k v =ᶠ[𝓝 (point2D X 0 + y • e₂)] f := by
    rwa [point2D_right_line]
  have hinv := edgeNormalJets_eq_iteratedDeriv (p₀ := point2D X 0) (n := e₁) (τ := e₂)
    norm_e₁ norm_e₂ inner_e₁_e₂ k y hv hpde'
  dsimp only at hinv
  have heq_ray : (fun ρ : ℝ ↦ v (point2D X 0 + y • e₂ + ρ • e₁)) =
      fun ρ : ℝ ↦ v (point2D (X + ρ) y) := funext fun ρ ↦ by rw [point2D_right_shift X y ρ]
  have heq_line : (fun s : ℝ ↦ v (point2D X 0 + s • e₂)) =
      fun s : ℝ ↦ v (point2D X s) := funext fun s ↦ by rw [point2D_right_line X s]
  have heq_norm : (fun s : ℝ ↦ normalDeriv v e₁ (point2D X 0 + s • e₂)) =
      fun s : ℝ ↦ normalDeriv v e₁ (point2D X s) := funext fun s ↦ by rw [point2D_right_line X s]
  rw [heq_ray, heq_line, heq_norm,
    edgeNormalJet0_right_eq_cartRightDeriv0, edgeNormalJet1_right_eq_cartRightDeriv1,
    edgeNormalJet2_right_eq_cartRightDeriv2, edgeNormalJet3_right_eq_cartRightDeriv3,
    edgeNormalJet4_right_eq_cartRightDeriv4] at hinv
  exact hinv

end Papers.arxiv_2103_12172
end
