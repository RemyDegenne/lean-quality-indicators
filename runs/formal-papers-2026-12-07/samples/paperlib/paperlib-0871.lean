@[expose] public section

open scoped ENNReal Pointwise

namespace NumericalAnalysis.OptimalRecovery

section KernelRadius

variable {V Y Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]
  [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem infoERadius_le_two_mul_iSup_ker (S : V →ₗ[ℝ] Z) (I : V →ₗ[ℝ] Y) {W : Set V}
    (hWne : W.Nonempty) (hWconv : Convex ℝ W) (hWsym : ∀ u ∈ W, -u ∈ W) :
    infoERadius S I W ≤ 2 * ⨆ w ∈ W ∩ LinearMap.ker I, ENNReal.ofReal ‖S w‖ := by
  rw [← infoEDiam_eq_two_mul_iSup_ker S I hWne hWconv hWsym,
    ← intrinsicRecoveryError_eq_infoERadius]
  exact intrinsicRecoveryError_le_infoEDiam S I W

end KernelRadius
end NumericalAnalysis.OptimalRecovery
end
