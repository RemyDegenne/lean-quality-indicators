public section

open FractionalIdeal Module NumberField NumberField.InfinitePlace

open scoped NumberField nonZeroDivisors

namespace NumberField

section SqrtThreeWitnesses

open Polynomial

@[simp] theorem equivClassGroupSingletonAdjoinRootSqrtThree_apply
    (w₀ : InfinitePlace (AdjoinRoot (X ^ 2 - C (3 : ℚ))))
    (c : PartialNarrowClassGroup (AdjoinRoot (X ^ 2 - C (3 : ℚ))) {w₀}) :
    equivClassGroupSingletonAdjoinRootSqrtThree w₀ c = PartialNarrowClassGroup.toClassGroup c := by
  simp only [equivClassGroupSingletonAdjoinRootSqrtThree]
  exact @PartialNarrowClassGroup.equivClassGroupSingletonOfIsTotallyReal_apply
    (AdjoinRoot (X ^ 2 - C (3 : ℚ))) _ _ isTotallyReal_adjoinRoot_sqrt_three
    finrank_adjoinRoot_sqrt_three w₀ c

end SqrtThreeWitnesses
end NumberField
end
