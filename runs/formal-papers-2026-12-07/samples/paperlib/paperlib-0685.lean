public section

open Topology

open TopologicalSpace

namespace PaperLib.TopologicalSpace

section PreimageAndCountable

@[simp, grind =]
theorem generateFrom_multiplicativeBasisClosure {X : Type*} (S : Set (Set X)) :
    generateFrom (multiplicativeBasisClosure S) = generateFrom S := by
  refine le_antisymm (generateFrom_anti (subset_multiplicativeBasisClosure S))
    (le_generateFrom ?_)
  exact (multiplicativeBasisClosure_subset_iff (B := {U : Set X | IsOpen[generateFrom S] U})
    (@isOpen_univ X (generateFrom S))
    (@isOpen_empty X (generateFrom S))
    fun _ hU _ hV ↦ @IsOpen.inter X (generateFrom S) _ _ hU hV).mpr
    fun _ hU ↦ isOpen_generateFrom_of_mem hU

end PreimageAndCountable
end PaperLib.TopologicalSpace
end
