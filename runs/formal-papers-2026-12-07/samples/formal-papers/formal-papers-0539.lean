@[expose] public section

namespace Papers.arxiv_2410_20977

noncomputable section

open Set Filter Topology

open scoped ENNReal NNReal InnerProductSpace Pointwise

section Convergence

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {ρ : ℝ} {f : X → EReal} {g : Y → EReal}
  (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
  (hf_wc : IsRhoWeaklyConvex ρ f) (hg_prop : TauCeti.IsProper g)
  (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
  (L : X →L[ℝ] Y) {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
  (hstep : (σ : ℝ) * ρ + θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1)
  (hL : Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1)
  {μ : ℝ} (hsharp : IsInfSharpLagrangian (lagrangian f g L) μ)

include hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc hσ hτ hθ hstep hL hsharp

theorem dualFirst_infDist_succ_le (hnondeg : 0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ))
    (x₀ : X) (y₀ : Y) (n : ℕ) :
    let z := dualFirstIterates f g L σ τ θ x₀ y₀; let S := saddlePointSet (lagrangian f g L)
    let R : ℝ := μ / (max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) - min
      ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
      ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ))))
    Metric.infDist (z n) S ≤ R → Metric.infDist (z (n + 1)) S ≤ Metric.infDist (z n) S := by
  intro z S R hn
  set A : ℝ := min ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
    ((1 - (σ : ℝ) * ρ - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)))
  set M : ℝ := max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ)))
  have hAM := contractCoeff_lt_max hf_wc.1 L hσ hτ hθ hnondeg
  have hMA : 0 < M - A := sub_pos.mpr hAM
  have hn1 := dualFirst_infDist_le_radius hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc L hσ hτ hθ
    hstep hL hsharp hnondeg x₀ y₀ n hn
  have hrec := dualFirst_dist_sq_recurrence hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc L hσ hτ hθ
    hstep hL hsharp x₀ y₀ n
  dsimp only at hn1 hrec
  set d₀ := Metric.infDist (z n) S; set d₁ := Metric.infDist (z (n + 1)) S
  have hmul : (M - A) * d₁ ≤ μ :=
    (mul_le_mul_of_nonneg_left hn1 hMA.le).trans_eq (mul_div_cancel₀ μ hMA.ne')
  have hsq : d₁ ^ 2 ≤ d₀ ^ 2 := le_of_mul_le_mul_left (le_trans
    (by nlinarith [Metric.infDist_nonneg (x := z (n + 1)) (s := S)]) hrec)
    ((contractCoeff_pos L hσ hτ hstep hL).trans hAM)
  nlinarith [Metric.infDist_nonneg (x := z n) (s := S),
    Metric.infDist_nonneg (x := z (n + 1)) (s := S)]

end Convergence
end
end Papers.arxiv_2410_20977
end
