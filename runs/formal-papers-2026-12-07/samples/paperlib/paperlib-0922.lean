public section

open Filter MeasureTheory Metric Set TopologicalSpace

open scoped ENNReal NNReal Topology

universe u v

namespace MeasureTheory

section ProductAhlforsAndPartitions

theorem piCoordConst_prod_nonneg {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] (m : ∀ i, Measure (X i)) (δ : Fin d → ℝ)
    (hreg : ∀ i, IsAhlforsRegular (δ i) (m i)) :
    0 ≤ ∏ i : Fin d, piCoordConst m δ hreg i :=
  Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (one_le_piCoordConst m δ hreg i)

end ProductAhlforsAndPartitions
end MeasureTheory
end
