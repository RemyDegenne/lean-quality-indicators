@[expose] public section

open scoped Cardinal

namespace Hypergraph

section IsEdgeCover

variable {V W : Type*}

lemma isEdgeCover_def (H : Hypergraph V) (K : Set (Set V)) :
    H.IsEdgeCover K ↔ K ⊆ E(H) ∧ ⋃₀ K = V(H) := Iff.rfl

end IsEdgeCover
end Hypergraph
end
