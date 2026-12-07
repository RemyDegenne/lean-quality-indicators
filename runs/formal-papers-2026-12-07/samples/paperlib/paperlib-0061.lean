@[expose] public section

open Set MeasureTheory Filter Topology ContinuousLinearMap

open scoped ComplexConjugate Real NNReal

open PaperLib.Analysis.RotationalWaterWaves

namespace WaterWave

section ContractionConstants

namespace GwBounds

variable (P : GwBounds)

lemma hLtot_pos : 0 < P.Ltot :=
  lt_of_lt_of_le (mul_pos P.hCflux_pos (add_pos P.hLN_pos P.hLM_pos)) (le_max_left _ _)

end GwBounds
end ContractionConstants
end WaterWave
end
