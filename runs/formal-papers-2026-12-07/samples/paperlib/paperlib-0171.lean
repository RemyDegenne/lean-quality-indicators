@[expose] public section

open Filter MeasureTheory Metric Set Topology

open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Convex

section CuttingSequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsCuttingSequence.isCompact {A : Set E} {P : ℕ → Set E}
    (hP : IsCuttingSequence A P) (k : ℕ) : IsCompact (P k) :=
  (isCompactPolyhedron_of_isCuttingSequence hP k).isCompact

end CuttingSequence
end Convex
end
