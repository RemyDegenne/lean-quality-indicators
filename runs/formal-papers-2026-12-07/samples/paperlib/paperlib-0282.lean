@[expose] public section

open Filter Set

open scoped Pointwise Topology InnerProductSpace RealInnerProductSpace

namespace VariationalAnalysis

section AffineFiber

theorem innerFrechetNormalCone_setOf_clm_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (A : E →L[ℝ] F) {x : E} {b : F} (hx : A x = b) :
    innerFrechetNormalCone {y : E | A y = b} x = ((A.ker)ᗮ : Set E) :=
  innerFrechetNormalCone_setOf_linearMap_eq_ker_orthogonal A.toLinearMap hx

end AffineFiber
end VariationalAnalysis
end
