public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped BigOperators ENNReal Function

namespace Papers.arxiv_2302_09643

section Enumeration

theorem card_pairwiseDisjoint_triples {n k : ℕ} :
    ((Finset.univ.filter (fun 𝒜 : Finset (Finset (Fin n)) ↦
        𝒜.card = k ∧ (∀ S ∈ 𝒜, S.card = 3) ∧
          ∀ S₁ ∈ 𝒜, ∀ S₂ ∈ 𝒜, S₁ ≠ S₂ → Disjoint S₁ S₂)).card : ℝ) =
      (1 / (k.factorial : ℝ)) * ∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ) := by
  change ((unorderedDisjointTriples n k).card : ℝ) = _
  have hmaps : ∀ S ∈ orderedDisjointTriples n k,
      Finset.univ.image S ∈ unorderedDisjointTriples n k := by
    intro S hS
    have hinj := orderedDisjointTriples_inj hS
    obtain ⟨hcard, hdisj⟩ := mem_orderedDisjointTriples_iff.mp hS
    refine mem_unorderedDisjointTriples_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro T hT
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hT
      exact hcard m
    · intro T₁ hT₁ T₂ hT₂ hne
      obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hT₁
      obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp hT₂
      exact hdisj (fun hEq ↦ hne (congrArg S hEq))
  have hfiber : ∀ 𝒜 ∈ unorderedDisjointTriples n k,
      ((orderedDisjointTriples n k).filter
        (fun S ↦ Finset.univ.image S = 𝒜)).card = k.factorial := by
    intro 𝒜 h𝒜
    obtain ⟨h𝒜card, h𝒜3, h𝒜disj⟩ := mem_unorderedDisjointTriples_iff.mp h𝒜
    let e : (Fin k ≃ ↥𝒜) ≃
        {S // S ∈ (orderedDisjointTriples n k).filter (fun S ↦ Finset.univ.image S = 𝒜)} :=
      { toFun := fun σ ↦
          ⟨fun m ↦ (σ m).1, Finset.mem_filter.mpr
            ⟨mem_orderedDisjointTriples_iff.mpr ⟨fun m ↦ h𝒜3 (σ m).1 (σ m).2,
              fun m₁ m₂ hne ↦ h𝒜disj (σ m₁).2 (σ m₂).2
                (fun hEq ↦ hne (σ.injective (Subtype.ext hEq)))⟩, by
              ext T
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ (σ m).2,
                fun hT ↦ ⟨σ.symm ⟨T, hT⟩, by simp⟩⟩⟩⟩
        invFun := fun ⟨S, hS⟩ ↦
          have h1 := Finset.mem_filter.mp hS
          Equiv.ofBijective
            (fun m ↦ ⟨S m, h1.2 ▸ Finset.mem_image_of_mem S (Finset.mem_univ m)⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun m₁ m₂ hEq ↦
                orderedDisjointTriples_inj h1.1 (congrArg Subtype.val hEq),
               by simp [Fintype.card_coe, h𝒜card]⟩)
        left_inv := fun _ ↦ by ext m; rfl
        right_inv := fun _ ↦ by ext m; rfl }
    have hcoe_card : Fintype.card ↥𝒜 = Fintype.card (Fin k) := by
      simp [Fintype.card_coe, h𝒜card]
    rw [← Fintype.card_coe, ← Fintype.card_congr e,
      Fintype.card_equiv (Fintype.equivOfCardEq hcoe_card.symm), Fintype.card_fin]
  have htotal : (orderedDisjointTriples n k).card =
      (unorderedDisjointTriples n k).card * k.factorial := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber,
      Finset.sum_const, smul_eq_mul]
  have hcast : ((orderedDisjointTriples n k).card : ℝ) =
      ((unorderedDisjointTriples n k).card : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast htotal
  rw [card_orderedDisjointTriples, Nat.cast_prod] at hcast
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  calc
    ((unorderedDisjointTriples n k).card : ℝ)
      = (((unorderedDisjointTriples n k).card : ℝ) * (k.factorial : ℝ)) / (k.factorial : ℝ) := by
        field_simp [hkf]
    _ = (∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ)) / (k.factorial : ℝ) := by
        rw [← hcast]
    _ = (1 / (k.factorial : ℝ)) * ∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ) := by
        ring

end Enumeration
end Papers.arxiv_2302_09643
end
end
