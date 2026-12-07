@[expose] public section

noncomputable section

open Filter Set Topology

open scoped Topology

namespace SymbolicDynamics.FullShift

section SubstIter

variable {A : Type*}

@[simp, grind =] theorem substIter_zero (ρ : A → List A) (a : A) : substIter ρ 0 a = [a] := rfl

end SubstIter
end SymbolicDynamics.FullShift
end
end
