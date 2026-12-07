public section

namespace PaperLib

universe u v u₁ v₁ u₂ v₂

namespace ResiduatedLattice

open _root_.PaperLib.Order

namespace ReconstructedChain

lemma le_mk_same {G : LayerGroupBunch.{u, v}} {s : G.Skeleton} {a b : BunchFiber G s} :
    (⟨s, a⟩ : ReconstructedChain G) ≤ ⟨s, b⟩ ↔ a ≤ b := by
  rw [le_def]; dsimp only
  rw [max_self, rho_self (x := (⟨s, a⟩ : ReconstructedChain G)),
    rho_self (x := (⟨s, b⟩ : ReconstructedChain G))]; simp [← le_iff_lt_or_eq]

end ReconstructedChain
end ResiduatedLattice
end PaperLib
end
