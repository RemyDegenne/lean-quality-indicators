public section

open scoped ENNReal

namespace WeightedGraph

section WeightedGraphHelpers

variable {V : Type*}

theorem vertexSetMeasure_union_le (μ : V → ℝ) (A B : Set V) :
    vertexSetMeasure μ (A ∪ B) ≤ vertexSetMeasure μ A + vertexSetMeasure μ B := by
  rw [vertexSetMeasure_def, vertexSetMeasure_def, vertexSetMeasure_def,
    tsum_subtype (A ∪ B) (fun x ↦ ENNReal.ofReal (μ x)),
    tsum_subtype A (fun x ↦ ENNReal.ofReal (μ x)),
    tsum_subtype B (fun x ↦ ENNReal.ofReal (μ x)), ← tsum_add]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
    simp [hxA, hxB, Set.indicator_of_mem, Set.indicator_of_notMem]

end WeightedGraphHelpers
end WeightedGraph
end
