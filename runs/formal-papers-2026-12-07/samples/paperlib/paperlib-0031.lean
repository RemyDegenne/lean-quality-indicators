@[expose] public section

open Filter MeasureTheory Metric Real Set

open scoped ENNReal Topology

noncomputable section

namespace PorousMedium

section BoundedGenerator

variable {X : Type*} [NormedAddCommGroup X]

theorem HasBoundedGeneratorAt.nonneg {J : ℝ → X → X} {x : X} {L : ℝ}
    (h : HasBoundedGeneratorAt J x L) : 0 ≤ L := by
  linarith [h zero_lt_one, norm_nonneg (J 1 x - x)]

end BoundedGenerator
end PorousMedium
end
end
