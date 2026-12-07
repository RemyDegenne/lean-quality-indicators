@[expose] public section

open Set Filter Metric MeasureTheory Measure

open scoped ENNReal NNReal Topology

namespace MeasureTheory

section DavidSemmesLatticeDef

namespace DavidSemmesLattice

section CubeMeasureWrappers

variable {m d : ℕ} {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
  {E : Set (EuclideanSpace ℝ (Fin m))}

theorem measure_cube_bounds (D : DavidSemmesLattice m E) (hμ : IsADRegularMeasureOn d C μ E)
    (Q : D.Cube) (hscale : ENNReal.ofReal (2 * Q.sideLength) ≤ Metric.ediam E) :
    ENNReal.ofReal (C⁻¹ * (1 / 1024 : ℝ) ^ d * Q.sideLength ^ d) ≤ μ Q.carrier ∧
      μ Q.carrier ≤ ENNReal.ofReal (C * (2 : ℝ) ^ d * Q.sideLength ^ d) :=
  Cube.measure_bounds hμ Q hscale

end CubeMeasureWrappers
end DavidSemmesLattice
end DavidSemmesLatticeDef
end MeasureTheory
end
