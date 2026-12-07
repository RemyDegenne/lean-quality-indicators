public section

namespace Semigroup

namespace OperatorSemigroup

section Generated

variable {D : Type*}

@[simp] theorem generated_eq_self (T : OperatorSemigroup D) :
    generated (T : Set (D → D)) = T :=
  le_antisymm (generated_le.mpr Set.Subset.rfl) (subset_generated (T : Set (D → D)))

end Generated
end OperatorSemigroup
end Semigroup
end
