public section

open Filter Set PaperLib

open scoped Topology

namespace Papers.arxiv_1111_3356

section NonVacuityWitness

theorem scalarizedDist_quadrantConeMetric (x y : ℝ × ℝ) :
    scalarizedDist nonnegQuadrantCone (1, 1) quadrantConeMetric x y = dist x y := by
  rw [scalarizedDist_apply, quadrantConeMetric_apply, gerstewitz_nonnegQuadrantCone_one_one,
    Prod.dist_eq, Real.dist_eq, Real.dist_eq]

end NonVacuityWitness
end Papers.arxiv_1111_3356
end
