public section

namespace Papers.arxiv_2109_02135

open Filter Function MeasureTheory Measure Metric Module Set Topology Manifold EuclideanGeometry

open scoped Real InnerProductSpace EuclideanSpace ENNReal NNReal

namespace FermiCurve

theorem hasDerivAt_tangentCoord_zero (F : FermiCurve) (k : Plane) :
    HasDerivAt (F.tangentCoord k) 1 0 := by
  have h := F.hasDerivAt_tangentCoord k 0
  rwa [add_zero, ← unitTangent_apply, real_inner_self_eq_norm_sq, F.norm_unitTangent, one_pow] at h

end FermiCurve
end Papers.arxiv_2109_02135
end
