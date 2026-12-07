@[expose] public section

open Filter Set

open scoped Topology Pointwise NNReal

namespace VariationalAnalysis

section CaratheodoryAndClosedness

theorem isClosed_preimage_toStrongDual_indexedConicHull_of_finite
    {T X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {v : T → StrongDual ℝ X} {I : Set T} (hI : I.Finite) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' indexedConicHull v I) := by
  rw [preimage_indexedConicHull_linearEquiv (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) v I]
  exact @isClosed_indexedConicHull_of_finite T (WeakDual ℝ X) _ _ _ _ _
    (WeakDual.instContinuousSMul ℝ) _ I hI

end CaratheodoryAndClosedness
end VariationalAnalysis
end
