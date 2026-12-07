@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal

open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section ConditionalTypesAndCovering

theorem card_condTypeClassFinset_eq_of_mem {U Y : Type*} [Fintype U] [Fintype Y]
    [DecidableEq U] [DecidableEq Y] {n : ℕ} (PUY : PMF (U × Y)) {y₁ y₂ : Fin n → Y}
    (hy₁ : y₁ ∈ typeClassFinset n (PUY.map Prod.snd))
    (hy₂ : y₂ ∈ typeClassFinset n (PUY.map Prod.snd)) :
    (condTypeClassFinset n PUY y₁).card = (condTypeClassFinset n PUY y₂).card := by
  obtain ⟨σ, rfl⟩ := exists_perm_comp_eq_of_mem_typeClassFinset hy₁ hy₂
  refine Finset.card_bij (fun u _ ↦ u ∘ σ) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
    (fun v hv ↦ ?_)
  · rw [mem_condTypeClassFinset_iff, mem_typeClassFinset_iff] at hu ⊢
    intro p
    have hcard : (Finset.univ.filter fun i : Fin n ↦ ((u ∘ σ) i, (y₁ ∘ σ) i) = p).card =
        (Finset.univ.filter fun i : Fin n ↦ (u i, y₁ i) = p).card :=
      Finset.card_bij (fun i _ ↦ σ i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ.symm j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
          σ.apply_symm_apply j⟩)
    rw [hcard, hu p]
  · ext i; simpa using congrFun h (σ.symm i)
  · refine ⟨v ∘ σ.symm, ?_, by ext i; simp⟩
    rw [mem_condTypeClassFinset_iff, mem_typeClassFinset_iff] at hv ⊢
    intro p
    have hcard : (Finset.univ.filter fun i : Fin n ↦ ((v ∘ σ.symm) i, y₁ i) = p).card =
        (Finset.univ.filter fun i : Fin n ↦ (v i, (y₁ ∘ σ) i) = p).card :=
      Finset.card_bij (fun i _ ↦ σ.symm i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ σ.symm.injective h)
        (fun j hj ↦ ⟨σ j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
          σ.symm_apply_apply j⟩)
    rw [hcard, hv p]

end ConditionalTypesAndCovering
end InformationTheory
end
end
