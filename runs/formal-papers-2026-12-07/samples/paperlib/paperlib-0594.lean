@[expose] public section

section ClassicalLevelAndColevel

namespace EquivariantBorsukUlam

section General

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [SMul (Multiplicative (ZMod 2)) X] [SMul (Multiplicative (ZMod 2)) Y]

theorem classicalColevel_eq_of_equivariantMap
    (f : EquivariantMap (Multiplicative (ZMod 2)) X Y)
    (g : EquivariantMap (Multiplicative (ZMod 2)) Y X) :
    classicalColevel X = classicalColevel Y :=
  le_antisymm (classicalColevel_le_of_equivariantMap f) (classicalColevel_le_of_equivariantMap g)

end General
end EquivariantBorsukUlam
end ClassicalLevelAndColevel
end
