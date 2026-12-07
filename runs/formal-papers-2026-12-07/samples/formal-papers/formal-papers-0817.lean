@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology ProbabilityTheory

open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2209_04664

section GeneralSubdifferential

variable {d : ℕ}

lemma fitzpatrickS_vsub_singleton {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (G : Set (EuclideanSpace ℝ (Fin d))) (x₀ z : EuclideanSpace ℝ (Fin d)) :
    fitzpatrickS S ((fun x ↦ x - x₀) '' G) (z - x₀) =
      fitzpatrickS S G z -
        (((pseudoInner S x₀ z - (1 / 2 : ℝ) * pseudoSq S x₀ : ℝ) : EReal)) := by
  have hshift : ∀ x : EuclideanSpace ℝ (Fin d),
      (((pseudoInner S (x - x₀) (z - x₀) - (1 / 2 : ℝ) * pseudoSq S (x - x₀) : ℝ) : EReal)) =
        (((pseudoInner S x z - (1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal)) -
          (((pseudoInner S x₀ z - (1 / 2 : ℝ) * pseudoSq S x₀ : ℝ) : EReal)) := by
    intro x
    rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]
    rw [pseudoInner_sub_left, pseudoInner_sub_right, pseudoInner_sub_right,
      pseudoSq_sub hS, pseudoInner_symm hS x x₀, pseudoSq_def S x₀]
    ring
  rcases G.eq_empty_or_nonempty with rfl | hG_ne
  · simp [fitzpatrickS_def]
  apply le_antisymm
  · rw [fitzpatrickS_def]
    refine iSup_le fun w ↦ iSup_le ?_
    rintro ⟨x, hxG, rfl⟩
    rw [hshift x]
    exact EReal.sub_le_sub (le_fitzpatrickS hxG z) le_rfl
  · set c : ℝ := pseudoInner S x₀ z - (1 / 2 : ℝ) * pseudoSq S x₀
    set ψ' := fitzpatrickS S ((fun x ↦ x - x₀) '' G) (z - x₀)
    rcases eq_or_ne ψ' ⊤ with htop | htop
    · rw [htop]
      exact le_top
    have hbot' : ψ' ≠ ⊥ := fitzpatrickS_ne_bot (S := S) (hG_ne.image _) (z - x₀)
    have hψ_le : fitzpatrickS S G z ≤ ((ψ'.toReal + c : ℝ) : EReal) := by
      rw [fitzpatrickS_def]
      refine iSup_le fun x ↦ iSup_le fun hxG ↦ ?_
      have hmem : x - x₀ ∈ (fun u ↦ u - x₀) '' G := ⟨x, hxG, rfl⟩
      have hle := (le_fitzpatrickS (S := S) hmem (z - x₀)).trans_eq
        (EReal.coe_toReal htop hbot').symm
      rw [hshift x, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hz_top : fitzpatrickS S G z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hψ_le
    have hz_bot : fitzpatrickS S G z ≠ ⊥ := fitzpatrickS_ne_bot (S := S) hG_ne z
    rw [← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_toReal htop hbot',
      EReal.coe_le_coe_iff] at hψ_le
    simp only [EReal.toReal_coe] at hψ_le
    rw [← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_toReal htop hbot',
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

end GeneralSubdifferential
end Papers.arxiv_2209_04664
end
end
