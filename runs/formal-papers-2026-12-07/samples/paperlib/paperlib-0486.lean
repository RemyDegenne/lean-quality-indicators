public section

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

section DistanceSpheres

variable {V W : Type*} [Fintype V]

@[simp]
theorem Iso.card_sphereFinset [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) (r : ℕ) :
    (H.sphereFinset (e u) r).card = (G.sphereFinset u r).card := by
  rw [← Iso.sphereFinset_map e, Finset.card_map]

end DistanceSpheres
end PaperLib.SimpleGraph
end
