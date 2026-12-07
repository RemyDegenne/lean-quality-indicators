@[expose] public section

universe u v w

namespace DorfmanAlgebra

section OperatorsAndBracket

variable {R : Type u} {G : Type v} {A : Type w} [CommRing R] [LieRing G] [LieAlgebra R G]

variable [AddCommGroup A] [Module R A] [LieRingModule G A] [LieModule R G A]

@[simp]
theorem extDerivZero_lie (f : A) (u : DorfmanAlgebra R G A) :
    ⁅mk (0 : G) (extDerivZero (R := R) f), u⁆ = 0 := by
  refine ext ?_ ?_
  · simp
  · simp

end OperatorsAndBracket
end DorfmanAlgebra
end
