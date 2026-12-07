public section

namespace PaperLib.LowDimTopology.QuantumInvariant.KnottedTrivalentKontsevich

open scoped BigOperators

open PaperLib.Topology

namespace FramedTrivalentSkeleton

lemma numEdges_triangleMove (G : FramedTrivalentSkeleton) (v : Fin G.numVertices) :
    (G.triangleMove v).numEdges = G.numEdges + 3 := by
  simp only [numEdges, triangleMove]
  omega

end FramedTrivalentSkeleton
end PaperLib.LowDimTopology.QuantumInvariant.KnottedTrivalentKontsevich
end
