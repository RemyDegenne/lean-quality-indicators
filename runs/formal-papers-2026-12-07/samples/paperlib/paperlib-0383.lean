public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter Set TauCeti

open scoped NNReal Topology

section ParabolicOscillationHolder

theorem holderOnWith_of_parabolic_oscillation_decay {E : Type*} [MetricSpace E]
    {S : Set (ParabolicSpaceTime E)} {u : ParabolicSpaceTime E → ℝ} {M R₀ ω₀ c η : ℝ}
    (hbound : ∀ z ∈ S, |u z| ≤ M)
    (hR₀ : 0 < R₀) (hc0 : 0 < c) (hc1 : c < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hosc : ∀ z₀ ∈ S, ∀ k : ℕ, ∀ z ∈ S, dist z z₀ < c ^ k * R₀ → |u z - u z₀| ≤ ω₀ * η ^ k) :
    let γ := parabolicOscillationHolderExp c η
    HolderOnWith (max (ω₀ / (η * R₀ ^ γ)) (2 * M / R₀ ^ γ)).toNNReal γ.toNNReal u S := by
  set γ := parabolicOscillationHolderExp c η
  by_cases hS : S.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hS
    have hM_nonneg : 0 ≤ M := (abs_nonneg (u z₀)).trans (hbound z₀ hz₀)
    have hR₀γ_pos : 0 < R₀ ^ γ := Real.rpow_pos_of_pos hR₀ γ
    have hC_nonneg : 0 ≤ max (ω₀ / (η * R₀ ^ γ)) (2 * M / R₀ ^ γ) :=
      (div_nonneg (by positivity) hR₀γ_pos.le).trans (le_max_right _ _)
    refine HolderOnWith.of_dist_le fun z hz w hw ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ hC_nonneg,
      Real.coe_toNNReal _ (parabolicOscillationHolderExp_pos hc0 hc1 hη0 hη1).le]
    exact abs_sub_le_of_parabolic_oscillation_decay hbound hR₀ hc0 hc1 hη0 hη1 hosc hz hw
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    exact holderOnWith_empty _ _ _

end ParabolicOscillationHolder
end PaperLib.Analysis.PDE
end
end
