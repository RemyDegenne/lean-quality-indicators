@[expose] public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Set Topology

open scoped ContDiff

namespace Real

section DyadicCutoff

theorem dyadicCutoff_def : dyadicCutoff = fun r : ℝ ↦ smoothTransition (2 - r) :=
  rfl

end DyadicCutoff
end Real
end
end
