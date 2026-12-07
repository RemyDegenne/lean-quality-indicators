public section

open MeasureTheory Filter SchwartzMap

open scoped Topology ContDiff InnerProductSpace BigOperators LineDeriv

namespace MaxwellLorentz

section PhaseSpace

namespace PhaseState

@[simp] theorem neg_A (Y : PhaseState) : (-Y).A = -Y.A := by rfl

end PhaseState
end PhaseSpace
end MaxwellLorentz
end
