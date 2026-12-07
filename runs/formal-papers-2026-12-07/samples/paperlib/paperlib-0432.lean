@[expose] public section

open scoped InnerProductSpace

namespace Optimization

section PointwiseOps

variable {ι : Type*}

@[simp, grind =]
theorem hadamardProd_cardIndicatorAux (x : EuclideanSpace ℝ ι) :
    hadamardProd x (cardIndicatorAux x) = 0 := by
  classical rw [hadamardProd_eq_zero_iff]; intro i; rw [cardIndicatorAux_apply]
  split_ifs with h <;> simp [h]

end PointwiseOps
end Optimization
end
