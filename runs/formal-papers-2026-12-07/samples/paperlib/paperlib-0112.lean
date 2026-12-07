@[expose] public section

open Filter Set

open scoped ENNReal NNReal Pointwise Topology

namespace Group

section CayleyBallsAndMetrics

variable {G : Type*} [Group G]

theorem cayleyWordDist_def (S : Set G) (g h : G) :
    cayleyWordDist S g h = cayleyWordLength S (g⁻¹ * h) := rfl

end CayleyBallsAndMetrics
end Group
end
