public section

noncomputable section

open Filter Metric Set

open scoped ContDiff Topology

namespace PaperLib.Geometry.ComplexGeometricAnalysis

section LogSmoothInterp

open TauCeti

theorem contDiff_logSmoothInterp : ContDiff ℝ ∞ logSmoothInterp := by
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (hasDerivAt_logSmoothInterp x).differentiableAt, ?_⟩
  rw [show deriv logSmoothInterp = interpDeriv from
    funext fun t ↦ (hasDerivAt_logSmoothInterp t).deriv]
  exact contDiff_interpDeriv

end LogSmoothInterp
end PaperLib.Geometry.ComplexGeometricAnalysis
end
end
