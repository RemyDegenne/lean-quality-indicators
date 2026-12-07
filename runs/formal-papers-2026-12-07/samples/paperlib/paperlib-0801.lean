@[expose] public section

open Filter Set

open scoped ContDiff RealInnerProductSpace Topology

namespace EuclideanGeometry

local notation "E2" => EuclideanSpace ℝ (Fin 2)

section PlanarFrenet

lemma planarCurveSpeed_pos_iff (γ : ℝ → E2) (θ : ℝ) :
    0 < planarCurveSpeed γ θ ↔ deriv γ θ ≠ 0 := norm_pos_iff

end PlanarFrenet
end EuclideanGeometry
end
