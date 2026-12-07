@[expose] public section

open Filter Set

open scoped NNReal

namespace Metric

section QuasiIsometryBridges

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

theorem _root_.IsometryEquiv.isCoarselyEquivalent (e : X ≃ᵢ Y) :
    @CoarseSpace.IsCoarselyEquivalent X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) :=
  e.isQuasiIsometric.isCoarselyEquivalent

end QuasiIsometryBridges
end Metric
end
