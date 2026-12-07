public section

open CategoryTheory Opposite Topology

open CategoryTheory.ActionCategory

open scoped ContinuousMap

universe v u w

namespace TauCeti.ActionGroupoid

noncomputable section

section ProjAndMaps

variable {G H K X Y Z : Type u} [Monoid G] [Monoid H] [Monoid K]
  [MulAction G X] [MulAction H Y] [MulAction K Z]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

variable (G X) in
theorem projMap_def : projMap G X = fatRealization.map
    (Functor.whiskerLeft SemiSimplexCategory.toSimplexCategory.op (projNerveMap G X)) := rfl

end ProjAndMaps
end
end TauCeti.ActionGroupoid
end
