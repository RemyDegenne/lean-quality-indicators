@[expose] public section

namespace SimpleGraph

open Set

section UniqueEdgeCycles

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem HasUniqueEdgeCycles.embedding (f : G ↪g H) (hH : H.HasUniqueEdgeCycles) :
    G.HasUniqueEdgeCycles :=
  hH.of_injective_hom (f := f.toHom) f.injective

end UniqueEdgeCycles
end SimpleGraph
end
