@[expose] public section

namespace SimpleGraph

universe u

section BallsAndKonig

variable {V : Type*}

theorem connected_induce_componentCompl {G : SimpleGraph V} {K : Set V}
    (C : G.ComponentCompl K) : (G.induce (C : Set V)).Connected := by
  classical
  obtain ⟨⟨u, hu⟩, hCu⟩ := C.exists_rep
  rw [connected_iff]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨u, hu, hCu⟩⟩⟩
  obtain ⟨hxK, hCx⟩ := hx
  obtain ⟨hyK, hCy⟩ := hy
  obtain ⟨p⟩ := ConnectedComponent.exact (hCx.trans hCy.symm)
  refine ⟨(p.map (Embedding.induce Kᶜ).toHom).induce (C : Set V) fun z hz ↦ ?_⟩
  rw [Walk.support_map] at hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  refine ⟨w.2, ?_⟩
  have hreach : (G.induce Kᶜ).Reachable ⟨x, hxK⟩ w := ⟨p.takeUntil w hw⟩
  exact (ConnectedComponent.sound hreach).symm.trans hCx

end BallsAndKonig
end SimpleGraph
end
