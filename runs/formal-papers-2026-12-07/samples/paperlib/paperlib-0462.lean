public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

open scoped Cardinal

universe u

section StructureAndSigma

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem hasNoIsolatedVertices_of_connected_nontrivial [Nontrivial V] (h : G.Connected) :
    G.HasNoIsolatedVertices := by
  rw [_root_.SimpleGraph.hasNoIsolatedVertices_iff]
  intro v
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := h.preconnected v w
  cases p with
  | nil => exact absurd rfl hvw.symm
  | cons hadj _ => exact ⟨_, hadj⟩

end StructureAndSigma
end PaperLib.SimpleGraph
end
