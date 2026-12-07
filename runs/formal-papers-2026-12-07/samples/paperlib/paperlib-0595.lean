public section

open Filter MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal PowerSeries Topology

namespace PaperLib.ProbabilityTheory

theorem isNondegeneratePSDSeries_C_mul_iff {c : ℝ} (hc : 0 < c) {ω : ℝ⟦X⟧} :
    IsNondegeneratePSDSeries (PowerSeries.C c * ω) ↔ IsNondegeneratePSDSeries ω := by
  simp [isNondegeneratePSDSeries_iff, radius_C_mul hc.ne', mul_nonneg_iff_of_pos_left hc,
    mul_pos_iff_of_pos_left hc]

end PaperLib.ProbabilityTheory
end
