@[expose] public section

open scoped ENNReal ProbabilityTheory

namespace MeasureTheory

section EssentialInfimum

theorem essInf_coe_add_prod {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {ν₁ : Measure X₁} {ν₂ : Measure X₂} [SFinite ν₂]
    {H₁ : X₁ → ℝ} {H₂ : X₂ → ℝ}
    {c₁ c₂ : ℝ}
    (hc₁ : essInf (fun x₁ ↦ (H₁ x₁ : EReal)) ν₁ = (c₁ : EReal))
    (hc₂ : essInf (fun x₂ ↦ (H₂ x₂ : EReal)) ν₂ = (c₂ : EReal)) :
    essInf (fun p : X₁ × X₂ ↦ ((H₁ p.1 + H₂ p.2 : ℝ) : EReal)) (ν₁.prod ν₂) =
      ((c₁ + c₂ : ℝ) : EReal) := by
  apply le_antisymm
  · by_contra hnot
    obtain ⟨r, hcr, hr⟩ := exists_coe_lt_essInf_of_coe_lt (not_le.mp hnot)
    have hε : 0 < (r - (c₁ + c₂)) / 2 := by linarith
    set s₁ : Set X₁ := {x₁ | H₁ x₁ < c₁ + (r - (c₁ + c₂)) / 2}
    set s₂ : Set X₂ := {x₂ | H₂ x₂ < c₂ + (r - (c₁ + c₂)) / 2}
    have hs₁_ne : ν₁ s₁ ≠ 0 := measure_sublevel_ne_zero_of_essInf_eq hc₁ hε
    have hs₂_ne : ν₂ s₂ ≠ 0 := measure_sublevel_ne_zero_of_essInf_eq hc₂ hε
    have hrect_ne : (ν₁.prod ν₂) (s₁ ×ˢ s₂) ≠ 0 := by
      rw [Measure.prod_prod]
      exact mul_ne_zero hs₁_ne hs₂_ne
    have hsub : s₁ ×ˢ s₂ ⊆ {p : X₁ × X₂ | H₁ p.1 + H₂ p.2 < r} := by
      rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
      simp only [s₁, s₂, Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
      linarith
    have hae_gt : ∀ᵐ p : X₁ × X₂ ∂(ν₁.prod ν₂), r < H₁ p.1 + H₂ p.2 := by
      filter_upwards [ae_lt_of_lt_essInf hr] with p hp
      exact EReal.coe_lt_coe_iff.mp hp
    exact hrect_ne (measure_mono_null (fun p hp ↦ lt_asymm (hsub hp)) (ae_iff.mp hae_gt))
  · refine le_essInf_of_ae_le _ ?_
    have hae₁ : ∀ᵐ p : X₁ × X₂ ∂(ν₁.prod ν₂), c₁ ≤ H₁ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_real_le_of_essInf_eq hc₁)
    have hae₂ : ∀ᵐ p : X₁ × X₂ ∂(ν₁.prod ν₂), c₂ ≤ H₂ p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_real_le_of_essInf_eq hc₂)
    filter_upwards [hae₁, hae₂] with p hp₁ hp₂
    exact EReal.coe_le_coe_iff.mpr (add_le_add hp₁ hp₂)

end EssentialInfimum
end MeasureTheory
end
