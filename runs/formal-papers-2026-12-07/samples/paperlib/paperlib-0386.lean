public section

open MeasureTheory Filter SchwartzMap

open scoped Topology ContDiff InnerProductSpace BigOperators LineDeriv

namespace MaxwellLorentz

section PhaseSpace

theorem fieldNorm_nonneg (β : ℝ) (A Pi : Vec2 → Vec2) : 0 ≤ fieldNorm β A Pi :=
  add_nonneg (polyWeightedL2Norm_nonneg β _) (polyWeightedL2Norm_nonneg β _)

end PhaseSpace
end MaxwellLorentz
end
