public section

noncomputable section

open Finset Polynomial TauCeti

open scoped BigOperators

namespace Papers.arxiv_2408_09287

theorem two_mul_zeroEntries_le_affineHypersurfaceCard {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {ℰ : Finset F} {A : F[X]}
    (hA : A ∈ nonVanishingSubmonoid ℰ) :
    2 * (ℰ.filter fun η ↦ lgVal (A.eval η) = 0).card ≤
      MvPolynomial.affineHypersurfaceCard F (kummerBivariate 2 A) := by
  classical
  set Z := ℰ.filter fun η ↦ lgVal (A.eval η) = 0
  have hsq : ∀ η ∈ Z, ∃ β : F, β ≠ 0 ∧ β ^ 2 = A.eval η := fun η hη ↦ by
    obtain ⟨hηℰ, hlg0⟩ := mem_filter.mp hη
    obtain ⟨β, hβ⟩ := lgVal_eq_zero_iff.mp hlg0
    have hβ0 : β ≠ 0 := fun h0 ↦ (mem_nonVanishingSubmonoid_iff.mp hA) η hηℰ
      (by rw [hβ, h0, mul_zero])
    exact ⟨β, hβ0, by rw [sq, ← hβ]⟩
  choose β hβ_ne hβ_sq using hsq
  let f : Z × Bool → Fin 2 → F := fun p ↦
    ![p.1.1, if p.2 then β p.1.1 p.1.2 else -β p.1.1 p.1.2]
  have hf_mem : ∀ p : Z × Bool,
      f p ∈ MvPolynomial.affineHypersurfaceZeroFinset F (kummerBivariate 2 A) := fun p ↦ by
    rw [MvPolynomial.mem_affineHypersurfaceZeroFinset_iff, eval_kummerBivariate]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    cases p.2 <;> simp [hβ_sq p.1.1 p.1.2, sub_self]
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨η₁, hη₁⟩, b₁⟩ ⟨⟨η₂, hη₂⟩, b₂⟩ heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    subst h0
    refine Prod.ext rfl ?_
    by_contra hne
    have h20 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
    have hneg_ne : β η₁ hη₁ ≠ -β η₁ hη₁ := fun h ↦
      hβ_ne η₁ hη₁ (mul_left_cancel₀ h20 (by linear_combination h))
    cases b₁ <;> cases b₂
    · exact hne rfl
    · exact hneg_ne h1.symm
    · exact hneg_ne h1
    · exact hne rfl
  rw [MvPolynomial.affineHypersurfaceCard_eq_card_zeroFinset,
    ← Fintype.card_coe (MvPolynomial.affineHypersurfaceZeroFinset F (kummerBivariate 2 A)),
    show 2 * Z.card = Fintype.card (Z × Bool) by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm]]
  exact Fintype.card_le_of_injective (fun p ↦ ⟨f p, hf_mem p⟩)
    (fun p₁ p₂ h ↦ hf_inj (congrArg Subtype.val h))

end Papers.arxiv_2408_09287
end
end
