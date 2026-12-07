@[expose] public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2101_05750

namespace Dynamics

section UltrametricCriteria

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {U : Set K} {φ : K → K} {x₀ : K} {r : ℝ}

theorem ball_subset_maxSiegelDiskOn_of_taylorBoundFrom_lt (hφ : IsBallAnalyticOn K U φ)
    (hind : IsIndifferentFixedPt φ x₀) (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ U)
    (hS : taylorBoundFrom 2 φ x₀ r < ENNReal.ofReal ‖deriv φ x₀‖) :
    Metric.ball x₀ r ⊆ maxSiegelDiskOn φ U x₀ :=
  ball_subset_maxSiegelDiskOn_of_isSiegelDiskRadiusOn
    (isSiegelDiskRadiusOn_of_taylorBoundFrom_lt hφ hind hr hball hS)

end UltrametricCriteria
end Dynamics
end Papers.arxiv_2101_05750
end
