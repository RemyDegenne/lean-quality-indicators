@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Set VectorField

open scoped ContDiff Manifold Topology

namespace LieAlgebra

section Trajectories

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [TopologicalSpace L]

variable {q : LinearMap.BilinForm ℝ L} {hnd : q.Nondegenerate} {u : ℝ → L} {s : Set ℝ}

section Calculus

variable [ContinuousSMul ℝ L]

theorem IsEulerArnoldSolutionOn.hasDerivWithinAt (hu : IsEulerArnoldSolutionOn q hnd u s) {t : ℝ}
    (ht : t ∈ s) : HasDerivWithinAt u (q.adAdjoint hnd (u t) (u t)) s t := by
  rw [← hu.2.2 t ht]
  exact hasFDerivWithinAt_iff_hasDerivWithinAt.mp (hu.2.1 t ht).hasFDerivWithinAt

end Calculus
end Trajectories
end LieAlgebra
end
end
