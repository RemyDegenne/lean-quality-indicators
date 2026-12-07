@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Set Topology

open scoped ENNReal Topology

section ProductDisjointOccurrence

variable {ι α : Type*}

@[simp, grind =]
theorem piOverride_of_notMem (ω η : ι → α) {K : Set ι} {i : ι} (hi : i ∉ K) :
    piOverride ω η K i = η i := by
  classical simp [piOverride_def, hi]

end ProductDisjointOccurrence
end ProbabilityTheory
end
