public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section IrGraph

variable {V W : Type*}

@[simp]
lemma Iso.irGraphIso_refl [Finite V] (G : SimpleGraph V) :
    Iso.irGraphIso (_root_.SimpleGraph.Iso.refl (G := G)) = _root_.SimpleGraph.Iso.refl :=
  RelIso.ext fun _ ↦ Subtype.ext (Set.image_id _)

end IrGraph
end PaperLib.SimpleGraph
end
