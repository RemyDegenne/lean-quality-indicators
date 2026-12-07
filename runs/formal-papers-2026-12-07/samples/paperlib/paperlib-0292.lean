@[expose] public section

namespace MetricGraph

open AlgebraicTopology PlanarDiagramSpace Submodule

section ThresholdsAndFiltration

variable {V BEdge Ray : Type*} [Fintype BEdge] (G : MetricGraph V BEdge Ray)

theorem strictMono_intrinsicCechThresholds : StrictMono G.intrinsicCechThresholds :=
  G.intrinsicCechThresholds.strictMono

end ThresholdsAndFiltration
end MetricGraph
end
