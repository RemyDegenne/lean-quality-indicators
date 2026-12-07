@[expose] public section

open Finset

namespace SimpleGraph

section OrderedRelativeExtremalNumber

section RelativeFinite

variable {V W : Type*} [Finite V] [Preorder V] [Preorder W]

theorem orderedRelativeExtremalNumber_le_iff (F : SimpleGraph V) (H : SimpleGraph W) (m : ℕ) :
    orderedRelativeExtremalNumber F H ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [Fintype G.edgeSet],
        G ≤ F → H.OrderedFree G → #G.edgeFinset ≤ m :=
  sSup_relEdgeCardSet_le_iff (· ≤ F) H.OrderedFree m

end RelativeFinite
end OrderedRelativeExtremalNumber
end SimpleGraph
end
