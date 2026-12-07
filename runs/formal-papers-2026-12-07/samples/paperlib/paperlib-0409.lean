@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set

open scoped ENNReal Topology

open PaperLib.Dynamics

namespace Dynamics

section OneSidedShift

namespace OneSidedSym

variable {J : Type*} {β : Set.Ioo (0 : ℝ) 1}

lemma dist_le_pow_iff (ω η : OneSidedSym J β) (N : ℕ) :
    dist ω η ≤ β.1 ^ N ↔ ∀ k < N, ω.seq k = η.seq k := by
  rw [dist_eq, symbolicDist_le_pow_iff β.2.1 β.2.2, natCast_le_separationTime_cyl_iff]

end OneSidedSym
end OneSidedShift
end Dynamics
end
