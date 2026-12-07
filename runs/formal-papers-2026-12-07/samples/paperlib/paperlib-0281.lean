@[expose] public section

namespace SurfaceFourSpace

open Filter Matrix

open scoped ContDiff Topology

theorem cross3_def (u v : Fin 3 → ℝ) : cross3 u v = crossProduct u v := rfl

end SurfaceFourSpace
end
