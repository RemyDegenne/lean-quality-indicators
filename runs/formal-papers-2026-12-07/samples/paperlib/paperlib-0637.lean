@[expose] public section

open Filter Finset Matrix

open scoped BigOperators Matrix Topology

namespace ProbabilityTheory

section Distributions

theorem sum_uniformDist (X : Type*) [Fintype X] [Nonempty X] :
    ∑ x : X, uniformDist X x = 1 :=
  (isProbDist_uniformDist X).sum_eq_one

end Distributions
end ProbabilityTheory
end
