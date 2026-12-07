public section

open scoped Pointwise

namespace Multiobjective

theorem approxEfficientSet_def {U F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (K : ProperCone ℝ F) (X : Set U) (f : U → F) (e : F) :
    approxEfficientSet K X f e = {x | IsApproxEfficient K X f e x} := by
  rfl

end Multiobjective
end
