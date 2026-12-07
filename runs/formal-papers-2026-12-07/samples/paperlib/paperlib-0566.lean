public section

open scoped ComplexOrder InnerProductSpace Matrix NNReal Topology

namespace Optimization

section TraceBallConeExplicit

variable (n : Type*) [Fintype n]

theorem hermTraceBallCone_subset_hermPsdCone (P : ℝ) :
    hermTraceBallCone n P ⊆ (ProperCone.hermPsdCone n : Set (Matrix.HermFrobenius n)) :=
  fun _ hX ↦ hX.1

end TraceBallConeExplicit
end Optimization
end
