public section

open Filter Function MeasureTheory Metric Real Set intervalIntegral

open scoped ContDiff NNReal Topology

universe u

namespace ODE

local notation "H[" τ ", " E "]" => C(Icc (-τ) 0, E)

section SpaceDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : ℝ}

theorem IsContDiffBoundedSnd.mono_of_isOpen_snd {k : ℕ∞} {Ω₁ Ω₂ : Set (ℝ × H[τ, E])}
    {F : ℝ × H[τ, E] → E} (hF : IsContDiffBoundedSnd k Ω₂ F) (hsub : Ω₁ ⊆ Ω₂)
    (hΩ₁ : ∀ p ∈ Ω₁, IsOpen {v | (p.1, v) ∈ Ω₁})
    (hΩ₂ : ∀ p ∈ Ω₂, IsOpen {v | (p.1, v) ∈ Ω₂}) :
    IsContDiffBoundedSnd k Ω₁ F := by
  rw [isContDiffBoundedSnd_iff_of_isOpen_snd hΩ₁]
  rw [isContDiffBoundedSnd_iff_of_isOpen_snd hΩ₂] at hF
  refine ⟨hF.1.mono hsub, fun p hp ↦ hF.2.1 p (hsub hp), fun j hj₁ hjk ↦ ?_⟩
  obtain ⟨hc, M, hM, hbd⟩ := hF.2.2 j hj₁ hjk
  exact ⟨hc.mono hsub, M, hM, fun p hp ↦ hbd p (hsub hp)⟩

end SpaceDefs
end ODE
end
