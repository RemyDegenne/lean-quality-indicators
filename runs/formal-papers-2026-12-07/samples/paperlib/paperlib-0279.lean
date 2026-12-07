@[expose] public section

open MeasureTheory Set Filter

open scoped Topology

namespace ProbabilityTheory

section ConditionalProjection

open scoped Matrix Matrix.Norms.Operator

section DriftProjection

variable {E F G : Type*} [MeasurableSpace E] [MeasurableSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

@[simp] lemma projectedDrift_zero (κ : Kernel E F) (x : E) :
    projectedDrift κ (0 : E × F → G) x = 0 := by
  simp [projectedDrift_apply]

end DriftProjection
end ConditionalProjection
end ProbabilityTheory
end
