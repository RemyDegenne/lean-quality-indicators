public section

noncomputable section

namespace BulkSurfaceSobolev

open HolderPotential (isC1Domain_of_isBoundedCkHolderDomain)

open MeasureTheory Metric Set PaperLib.Analysis.Sobolev TopologicalSpace TauCeti TauCeti.PDE

open scoped ENNReal InnerProductSpace NNReal Topology

section SurfaceH2H3

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin d))))

theorem opNorm_surfaceH3ToH2L_le_one : ‖surfaceH3ToH2L hΩ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact norm_surfaceH3ToH2L_le hΩ u

end SurfaceH2H3
end BulkSurfaceSobolev
end
end
