public section

universe u

namespace PaperLib.RibbonGraph

open TauCeti

@[simp] theorem card_D_segmentMap : Fintype.card segmentMap.D = 2 := by
  rw [segmentMap_def, BipartiteRibbonGraph.card_D_toRibbonGraph,
    BipartiteRibbonGraph.card_E_segmentDessin]

end PaperLib.RibbonGraph
end
