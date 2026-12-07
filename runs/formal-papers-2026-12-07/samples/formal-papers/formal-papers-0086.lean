@[expose] public section

open Finset Function

namespace Papers.arxiv_2506_11866

section Compactness

theorem colorable_iff_forall_finset_induce_colorable {V : Type*} (H : SimpleGraph V) (k : ℕ) :
    H.Colorable k ↔ ∀ S : Finset V, (H.induce (S : Set V)).Colorable k := by
  refine ⟨fun hc S ↦ colorable_induce hc (S : Set V), fun hfin ↦ ?_⟩
  cases k with
  | zero =>
    rcases isEmpty_or_nonempty V with hE | hne
    · exact SimpleGraph.Colorable.of_isEmpty 0
    · obtain ⟨v⟩ := hne
      have hEmpty : IsEmpty (({v} : Finset V) : Set V) := by
        rw [← SimpleGraph.colorable_zero_iff (G := H.induce (({v} : Finset V) : Set V))]
        exact hfin ({v} : Finset V)
      exact (hEmpty.false ⟨v, by simp⟩).elim
  | succ m =>
    classical
    let _ : TopologicalSpace (Fin (m + 1)) := ⊥
    have hdisc : DiscreteTopology (Fin (m + 1)) := ⟨rfl⟩
    let Edge := {p : V × V // H.Adj p.1 p.2}
    let validSet : Edge → Set (V → Fin (m + 1)) := fun e ↦ {f | f e.1.1 ≠ f e.1.2}
    have hclosed : ∀ e : Edge, IsClosed (validSet e) := fun e ↦ by
      have hcont : Continuous (fun f : V → Fin (m + 1) ↦ (f e.1.1, f e.1.2)) :=
        (continuous_apply e.1.1).prodMk (continuous_apply e.1.2)
      exact (isClosed_discrete {q : Fin (m + 1) × Fin (m + 1) | q.1 ≠ q.2}).preimage hcont
    have hfip : ∀ F : Finset Edge, (⋂ e ∈ F, validSet e).Nonempty := fun F ↦ by
      let S : Finset V := F.biUnion fun e ↦ ({e.1.1, e.1.2} : Finset V)
      obtain ⟨c⟩ := hfin S
      let f : V → Fin (m + 1) := fun v ↦ if hv : v ∈ S then c ⟨v, hv⟩ else 0
      refine ⟨f, Set.mem_iInter₂.mpr fun e heF ↦ ?_⟩
      have he1 : e.1.1 ∈ S := Finset.mem_biUnion.mpr ⟨e, heF, by simp⟩
      have he2 : e.1.2 ∈ S := Finset.mem_biUnion.mpr ⟨e, heF, by simp⟩
      change f e.1.1 ≠ f e.1.2
      simp only [f, he1, he2, ↓reduceDIte]
      exact c.valid e.2
    obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty hclosed hfip
    exact ⟨SimpleGraph.Coloring.mk f fun {u v} huv ↦ Set.mem_iInter.mp hf ⟨(u, v), huv⟩⟩

end Compactness
end Papers.arxiv_2506_11866
end
