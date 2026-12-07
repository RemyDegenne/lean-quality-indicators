public section

namespace SimpleGraph

section CycleClassification

theorem exists_iso_cycleGraph_of_connected_isRegularOfDegree_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hc : G.Connected) (hreg : G.IsRegularOfDegree 2) :
    3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hcyc : G.IsCycles := fun v _ ↦ by rw [ncard_neighborSet, hreg v]
  obtain ⟨v₀⟩ := hc.nonempty
  let c : G.ConnectedComponent := G.connectedComponentMk v₀
  have hsupp : c.supp = Set.univ := by
    ext w
    simp only [ConnectedComponent.mem_supp_iff, c, ConnectedComponent.eq, Set.mem_univ, iff_true]
    exact (hc v₀ w).symm
  have hcard : c.supp.ncard = Fintype.card V := by
    rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hv₀ : (G.neighborSet v₀).Nonempty := by
    rw [← Set.ncard_pos, ncard_neighborSet, hreg v₀]
    omega
  obtain ⟨hle, ⟨iso⟩⟩ := isCycles_component_iso_cycleGraph hcyc ⟨v₀, rfl, hv₀⟩
  rw [hcard] at hle iso
  let phi : G ≃g c.toSimpleGraph :=
    { toFun := fun v ↦ ⟨v, (c.mem_supp_iff v).mpr (ConnectedComponent.sound (hc v₀ v).symm)⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨hle, ⟨phi.trans iso⟩⟩

end CycleClassification
end SimpleGraph
end
