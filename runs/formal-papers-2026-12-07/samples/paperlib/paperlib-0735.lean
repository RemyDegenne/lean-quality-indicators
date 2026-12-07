public section

noncomputable section

open Filter MeasureTheory Metric Set

open scoped ENNReal InnerProductSpace MeasureTheory NNReal Topology

namespace EllipticPDE

theorem pLaplacianFlux_def (p t : ℝ) : pLaplacianFlux p t = max t 0 ^ (p - 1) := by
  rfl

end EllipticPDE
end
end
