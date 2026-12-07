public section

open Filter Set TopologicalSpace Topology MeasureTheory

open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section AssocMeasure

theorem monotoneOn_distFun {U : TopologicalSpace.Opens ℝ} (hU : Convex ℝ (U : Set ℝ))
    (μ : Measure ↥U) [IsLocallyFiniteMeasure μ] (z : ↥U) :
    MonotoneOn (distFun μ z) (U : Set ℝ) := fun a ha b hb hab ↦ by
  have hsub := distFun_sub_eq hU μ z (show (⟨a, ha⟩ : ↥U) ≤ ⟨b, hb⟩ from hab)
  linarith [measureReal_nonneg (μ := μ) (s := Set.Ioc (⟨a, ha⟩ : ↥U) ⟨b, hb⟩)]

end AssocMeasure
end PaperLib.MeasureTheory
end
