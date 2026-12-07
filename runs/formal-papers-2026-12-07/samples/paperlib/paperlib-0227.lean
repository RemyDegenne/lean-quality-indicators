@[expose] public section

open Finset Function Matrix Relation

open scoped Pointwise

namespace Dynamics

section FullIndecomposability

theorem IsFullyIndecomposable.nonempty {Idx : Type*} {P : Idx → Idx → Prop}
    (h : IsFullyIndecomposable P) : Nonempty Idx := h.2.1

end FullIndecomposability
end Dynamics
end
