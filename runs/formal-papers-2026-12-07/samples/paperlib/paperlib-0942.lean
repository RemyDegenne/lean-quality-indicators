@[expose] public section

open Filter MeasureTheory Set

open scoped Topology

namespace ProbabilityTheory.DiscreteHeat

theorem tsum_discreteHeatKernel_weighted_l1_l2_le {α τ δ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    (Λ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    Summable (fun x : ℤ ↦ (discreteHeatKernel α τ x) ^ 2 * Real.exp (2 * Λ * |(x : ℝ)|)) ∧
      (∑' x : ℤ, discreteHeatKernel α τ x * Real.exp (Λ * |(x : ℝ)|)) ≤
        8 * (1 + α * τ) ^ (-(1 - δ) / 2) *
          Real.exp (δ * α * (Real.cosh ((Λ + 1) / δ) - 1) * τ) ∧
      (∑' x : ℤ, (discreteHeatKernel α τ x) ^ 2 * Real.exp (2 * Λ * |(x : ℝ)|)) ≤
        8 * (1 + α * τ) ^ (-(1 - δ)) *
          Real.exp (2 * δ * α * (Real.cosh ((Λ + 1) / δ) - 1) * τ) := by
  let β : ℝ := (Λ + 1) / δ
  let M : ℝ := 2 * (1 + α * τ) ^ (-(1 / 2 : ℝ))
  let E : ℝ := 2 * Real.exp (α * (Real.cosh β - 1) * τ)
  have h1aτ_nn : 0 ≤ 1 + α * τ := by positivity
  obtain ⟨_, hl1, hl2_sum, hl2⟩ := weighted_l1_l2_of_unweighted_and_exp_moment
    (discreteHeatKernel_nonneg α τ) (by positivity : 0 ≤ M) (by positivity : 0 ≤ E) hδ
    (discreteHeatKernel_le_nash hα hτ) (summable_discreteHeatKernel_mul_exp_abs α τ β)
    (tsum_discreteHeatKernel_mul_exp_abs_le hα hτ β)
  have h2_1 : (2 : ℝ) ^ (1 - δ) * (2 : ℝ) ^ δ = 2 := by
    rw [← Real.rpow_add zero_lt_two, sub_add_cancel, Real.rpow_one]
  have h2_2 : (2 : ℝ) ^ (2 * (1 - δ)) * (2 : ℝ) ^ (2 * δ) = 4 := by
    rw [← Real.rpow_add zero_lt_two, show 2 * (1 - δ) + 2 * δ = (2 : ℝ) by ring, Real.rpow_two]
    norm_num
  have hME1 : 4 * M ^ (1 - δ) * E ^ δ =
      8 * (1 + α * τ) ^ (-(1 - δ) / 2) * Real.exp (δ * α * (Real.cosh β - 1) * τ) := by
    dsimp only [M, E]
    rw [Real.mul_rpow zero_le_two (by positivity), Real.mul_rpow zero_le_two (Real.exp_pos _).le,
      ← Real.rpow_mul h1aτ_nn, ← Real.exp_mul,
      show -(1 / 2 : ℝ) * (1 - δ) = -(1 - δ) / 2 by ring,
      show α * (Real.cosh β - 1) * τ * δ = δ * α * (Real.cosh β - 1) * τ by ring]
    linear_combination 4 * (1 + α * τ) ^ (-(1 - δ) / 2) *
      Real.exp (δ * α * (Real.cosh β - 1) * τ) * h2_1
  have hME2 : 2 * M ^ (2 * (1 - δ)) * E ^ (2 * δ) =
      8 * (1 + α * τ) ^ (-(1 - δ)) * Real.exp (2 * δ * α * (Real.cosh β - 1) * τ) := by
    dsimp only [M, E]
    rw [Real.mul_rpow zero_le_two (by positivity), Real.mul_rpow zero_le_two (Real.exp_pos _).le,
      ← Real.rpow_mul h1aτ_nn, ← Real.exp_mul,
      show -(1 / 2 : ℝ) * (2 * (1 - δ)) = -(1 - δ) by ring,
      show α * (Real.cosh β - 1) * τ * (2 * δ) = 2 * δ * α * (Real.cosh β - 1) * τ by ring]
    linear_combination 2 * (1 + α * τ) ^ (-(1 - δ)) *
      Real.exp (2 * δ * α * (Real.cosh β - 1) * τ) * h2_2
  exact ⟨hl2_sum, hl1.trans_eq hME1, hl2.trans_eq hME2⟩

end ProbabilityTheory.DiscreteHeat
end
