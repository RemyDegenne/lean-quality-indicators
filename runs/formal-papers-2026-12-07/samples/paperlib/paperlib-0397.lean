public section

open scoped InnerProductSpace Matrix

namespace Matrix

section Hollow

theorem hollow_add_diagPart {n R : Type*} [AddMonoid R] [DecidableEq n] (A : Matrix n n R) :
    A.hollow + A.diagPart = A := by
  ext i j; by_cases hij : i = j <;> simp [hij, diagPart_apply_eq, diagPart_apply_ne]

end Hollow
end Matrix
end
