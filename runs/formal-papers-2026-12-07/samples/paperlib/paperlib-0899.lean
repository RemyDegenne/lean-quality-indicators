@[expose] public section

open Filter MeasureTheory Metric Set Topology

open scoped ENNReal NNReal BigOperators

namespace Complex

namespace BallDirichletSpace

section Hilbert

variable {n : ℕ} {α : ℝ}

@[simp] theorem toLp_smul (c : ℂ) (f : BallDirichletSpace n α) : (c • f).toLp = c • f.toLp := rfl

end Hilbert
end BallDirichletSpace
end Complex
end
