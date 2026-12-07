@[expose] public section

universe u u₁ u₂ u₃ v v₁ v₂ v₃

namespace Quiver

section EquivalencesAndPredicates

theorem IsRootedGraph.ofRootedEquiv {V : Type u₁} {W : Type u₂}
    [Quiver.{v₁} V] [Quiver.{v₂} W] {R : V} {S : W}
    (e : RootedEquiv V R W S) (h : IsRootedGraph W S) : IsRootedGraph V R := fun w ↦ by
  obtain ⟨p⟩ := h (e.objEquiv w)
  exact ⟨Path.cast e.symm_apply_root (e.objEquiv.symm_apply_apply w)
    (e.symm.toEquiv.toPrefunctor.mapPath p)⟩

end EquivalencesAndPredicates
end Quiver
end
