@[expose] public section

namespace TauCeti

namespace DualGraph

open Finset

universe u u' v

section Subdivide

variable {ι : Type v} (G : DualGraph.{u, v} ι)

@[grind =]
lemma subdivideOneIso_edgeEquiv (e : G.Edge) (k : Fin (1 : ℕ+)) :
    G.subdivideOneIso.edgeEquiv (e, k) = e := rfl

end Subdivide
end DualGraph
end TauCeti
end
