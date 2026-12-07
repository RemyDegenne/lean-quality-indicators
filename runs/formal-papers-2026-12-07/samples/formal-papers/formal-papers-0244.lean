public section

namespace Papers.arxiv_2304_06149

open AddMonoidHom (mulLeft mulRight)

open Ring (elemLeftAnnihilator elemRightAnnihilator)

section WCoreAndVDualCore

variable {R : Type*} [Ring R] [StarRing R]

theorem isDualCoreInverseOf_iff_isReflexiveRprinLprinInverse {a x : R} :
    StarRing.IsDualCoreInverseOf a x ↔
      IsReflexiveRprinLprinInverse a (Submodule.span Rᵐᵒᵖ ({star a} : Set R))
        (Submodule.span R ({a} : Set R)) x := by
  rw [← isFDualCoreInverse_one_iff_isDualCoreInverseOf]
  simpa only [inv_one, Units.val_one, one_mul] using
    isFDualCoreInverse_iff_isReflexiveRprinLprinInverse (a := a) (x := x) (f := (1 : Rˣ))
      (IsSelfAdjoint.one R)

end WCoreAndVDualCore
end Papers.arxiv_2304_06149
end
