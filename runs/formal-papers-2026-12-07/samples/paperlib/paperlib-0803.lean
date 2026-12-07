@[expose] public section

section BreadthFoundations

namespace Order

theorem hasBreadthLE_succ_iff {P : Type*} [SemilatticeSup P] {n : ℕ} :
    HasBreadthLE P (n + 1) ↔
      ∀ (X : Finset P) (hX : X.Nonempty),
        ∃ (Y : Finset P) (hY : Y.Nonempty),
          Y ⊆ X ∧ Y.card ≤ n + 1 ∧ Y.sup' hY id = X.sup' hX id := by
  rw [hasBreadthLE_iff]
  refine ⟨fun h X hX ↦ ?_, fun h X hX ↦ ?_⟩
  · obtain ⟨Y, hYX, hcard, hlub⟩ := h X hX
    rcases Y.eq_empty_or_nonempty with rfl | hY
    · have ⟨x₀, hx₀⟩ := hX
      have hx₀_eq : ({x₀} : Finset P).sup' (Finset.singleton_nonempty x₀) id = X.sup' hX id := by
        rw [Finset.sup'_singleton, id]
        exact le_antisymm (Finset.le_sup' (f := id) hx₀) (hlub.2 (by simp [upperBounds]))
      exact ⟨{x₀}, Finset.singleton_nonempty x₀, Finset.singleton_subset_iff.mpr hx₀,
        by simp, hx₀_eq⟩
    · exact ⟨Y, hY, hYX, hcard, (Finset.isLUB_sup' hY).unique hlub⟩
  · obtain ⟨Y, hY, hYX, hcard, heq⟩ := h X hX
    exact ⟨Y, hYX, hcard, heq ▸ Finset.isLUB_sup' hY⟩

end Order
end BreadthFoundations
end
