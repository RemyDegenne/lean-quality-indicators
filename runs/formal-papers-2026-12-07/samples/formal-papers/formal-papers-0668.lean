public section

namespace Papers.arxiv_2402_04107

open Filter MeasureTheory Metric MulAction Set Topology UpperHalfPlane

open TauCeti.Fuchsian

open scoped MatrixGroups Pointwise Real ENNReal

theorem selbergMinimalHeatKernelGeodesic_def :
    selbergMinimalHeatKernelGeodesic =
      fun t l ↦ Real.exp (-t / 4) * hyperbolicHeatKernelGeodesic t l := by
  funext t l
  rw [neg_div]
  exact selbergMinimalHeatKernelGeodesic_apply t l

end Papers.arxiv_2402_04107
end
