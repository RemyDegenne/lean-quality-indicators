@[expose] public section

open Set

open scoped InnerProductSpace NNReal

namespace MonotoneOperator

section PositiveSeminorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem isMetricNonexpansive_def (P : E →L[ℝ] E) (N : E → E) :
    IsMetricNonexpansive P N = (∀ x y : E, metricNorm P (N x - N y) ≤ metricNorm P (x - y)) := rfl

end PositiveSeminorm
end MonotoneOperator
end
