public section

namespace Matrix

open MulOpposite

open scoped Matrix

universe u v

namespace RowSpace

section OuterProduct

variable {N : Type u} {R : Type v}

section BasicOuter

variable [Mul R] [Star R]

@[simp] theorem rowOuter_smul_left {S : Type*} [Star S] [SMul S R] [IsScalarTower S R R]
    [StarModule S R] (s : S) (u v : RowSpace N R) : rowOuter (s • u) v = star s • rowOuter u v := by
  ext i j; simp [star_smul, smul_mul_assoc]

end BasicOuter
end OuterProduct
end RowSpace
end Matrix
end
