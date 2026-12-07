public section

open scoped BigOperators ENNReal

namespace ProbabilityTheory.MoserTardos

universe u v w

section WitnessTrees

variable {V : Type u} {I : Type w}

@[simp, grind =]
theorem mem_probeNbr_iff [Fintype I] [DecidableEq V]
    (scopeE : Finset V) (scope : I → Finset V) (j : I) :
    j ∈ probeNbr scopeE scope ↔ ¬ Disjoint scopeE (scope j) := by simp [probeNbr_def]

end WitnessTrees
end ProbabilityTheory.MoserTardos
end
