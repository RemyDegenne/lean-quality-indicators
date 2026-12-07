public section

open Filter Function Metric Set TopologicalSpace Topology intervalIntegral PaperLib

open scoped ENNReal NNReal Real

namespace Papers.arxiv_1804_08103

namespace Complex

open _root_.Complex

section Operators

theorem exists_mul_ne_mul_holomorphicDiskCLM {R : ℝ} (hR : 0 < R) :
    ∃ A B : HolomorphicDisk R →L[ℂ] HolomorphicDisk R, A * B ≠ B * A := by
  let U : HolomorphicDisk R →L[ℂ] HolomorphicDisk R :=
    (HolomorphicDiskZero R).subtypeL.comp (shiftOp R)
  refine ⟨backwardShiftOp hR, U, fun hcomm ↦ ?_⟩
  have hev := congrArg (fun T : HolomorphicDisk R →L[ℂ] HolomorphicDisk R ↦ T (monomialDisk R 0))
    hcomm
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def] at hev
  simp only [U, ContinuousLinearMap.comp_apply, shiftOp_monomialDisk, Submodule.subtypeL_apply,
    coe_monomialDiskZero, backwardShiftOp_monomialDisk_succ, backwardShiftOp_monomialDisk_zero,
    map_zero] at hev
  exact monomialDisk_ne_zero hR 0 hev

end Operators
end Complex
end Papers.arxiv_1804_08103
end
