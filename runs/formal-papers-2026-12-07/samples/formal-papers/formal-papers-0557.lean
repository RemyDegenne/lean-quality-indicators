public section

open Filter Set MeasureTheory intervalIntegral

open scoped Matrix Matrix.Norms.Operator RealInnerProductSpace Topology NNReal

namespace Papers.arxiv_2404_13429

section QuasiperiodicExample1

theorem quasiEx1Drift_periodic (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (fun t ↦ quasiEx1Drift Ω t x) 1 := fun t ↦ by
  simp only [quasiEx1Drift_def, show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

end QuasiperiodicExample1
end Papers.arxiv_2404_13429
end
