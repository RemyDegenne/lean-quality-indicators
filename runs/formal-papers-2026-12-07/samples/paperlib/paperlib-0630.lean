@[expose] public section

open Filter Function MeasureTheory Set

open scoped Matrix

namespace Dynamics

section TowerHeights

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

theorem rauzyTowerHeightIter_succ (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) (β : 𝒜) :
    rauzyTowerHeightIter π ℓ (n + 1) β =
      ∑ γ : 𝒜, (rauzyVeechStepMatrix n π ℓ γ β).toNat * rauzyTowerHeightIter π ℓ n γ := by
  simpa [rauzyVeechCocycleMatrix_one_step] using rauzyTowerHeightIter_add π ℓ n 1 β

end TowerHeights
end Dynamics
end
