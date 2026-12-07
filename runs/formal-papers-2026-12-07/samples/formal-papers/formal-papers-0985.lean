public section

noncomputable section

open MeasureTheory Filter Set Real

open scoped Topology ContDiff

namespace Papers.arxiv_2201_04436.PDE

@[simp, grind =]
theorem isOnePhaseStefanSol_iff (ρ l k₀ c₀ θf θ₀ δ p : ℝ) (H θ : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    IsOnePhaseStefanSol ρ l k₀ c₀ θf θ₀ δ p H θ s ↔
      s 0 = 0 ∧ (∀ t > 0, 0 < s t ∧ DifferentiableAt ℝ s t) ∧
      (∀ t > 0, θ 0 t = θ₀) ∧ (∀ t > 0, θ (s t) t = θf) ∧
      (∀ t > 0, DifferentiableWithinAt ℝ (fun x ↦ θ x t) (Set.Iic (s t)) (s t) ∧
        k₀ * derivWithin (fun x ↦ θ x t) (Set.Iic (s t)) (s t) = -ρ * l * deriv s t) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), θf ≤ θ x t ∧
        DifferentiableAt ℝ (fun τ ↦ θ x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ θ ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ thermalConductivity k₀ θf θ₀ δ p (θ ξ t) * partialX θ ξ t) x ∧
        ρ * specificHeat c₀ θf θ₀ δ p (θ x t) * partialT θ x t =
          deriv (fun ξ ↦ thermalConductivity k₀ θf θ₀ δ p (θ ξ t) * partialX θ ξ t) x - H x t) :=
  Iff.rfl

end Papers.arxiv_2201_04436.PDE
end
end
