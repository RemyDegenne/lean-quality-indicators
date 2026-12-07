public section

open Equiv Finset TauCeti

namespace KnotTheory.ConcordanceTorusVassiliev

@[simp] theorem conwayC2WeightSystem_parallelTwoChord (R : Type*) [Ring R] :
    (conwayC2WeightSystem R).1 parallelTwoChord = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h parallelTwoChord_ne_crossedTwoChord

end KnotTheory.ConcordanceTorusVassiliev
end
