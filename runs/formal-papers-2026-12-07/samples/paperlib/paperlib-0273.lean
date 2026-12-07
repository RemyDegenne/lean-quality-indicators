public section

open scoped Matrix

namespace PaperLib

namespace ThirdOrderTensor

section Symmetries

variable {I R : Type*}

theorem rankOneOuter_isKleinmanSymmetric [CommSemigroup R] (u : I → R) :
    (rankOneOuter u u u).IsKleinmanSymmetric :=
  ⟨fun i j k ↦ by simp only [rankOneOuter_apply]; rw [mul_assoc, mul_comm (u i)],
    rankOneOuter_isPiezoelectric u u⟩

end Symmetries
end ThirdOrderTensor
end PaperLib
end
