public section

namespace CommJordan

open PaperLib.CommJordan

open scoped PaperLib.CommJordan

attribute [local instance 100] LieRing.ofAssociativeRing

section JordanInverseCharacterization

section ImplicitRing

variable {R J : Type*} [CommRing R] [NonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]

theorem IsJordanInverse.tripleMulOp_eq_one {x y : J} (h : IsJordanInverse R x y) :
    tripleMulOp R x y = 1 := by
  have hmul : tripleMulOp R x y * CommJordan.quadOp R x = CommJordan.quadOp R x :=
    (isUnit_of_invertible (2 : R)).smul_left_cancel.mp (by
      rw [two_smul_tripleMulOp_mul_quadOp, ((isJordanInverse_iff R x y).mp h).1,
        polarizedQuadOp_self])
  rw [← mul_one (tripleMulOp R x y), ← h.quadOp_mul_quadOp, ← mul_assoc, hmul, h.quadOp_mul_quadOp]

end ImplicitRing
end JordanInverseCharacterization
end CommJordan
end
