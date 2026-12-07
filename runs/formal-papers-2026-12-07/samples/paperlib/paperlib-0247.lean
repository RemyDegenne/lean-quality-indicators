public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ConcreteWitnesses

theorem not_isAcyclic_wallGraph_two : ¬ (wallGraph 2).IsAcyclic :=
  not_isAcyclic_wallGraph (by omega)

end ConcreteWitnesses
end PaperLib.SimpleGraph
end
