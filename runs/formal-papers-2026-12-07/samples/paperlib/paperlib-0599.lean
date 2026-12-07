@[expose] public section

open MeasureTheory

namespace EuclideanGeometry

section UpperDensities

theorem m1SquareReal_def : m1SquareReal = sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
    NullMeasurableSet A volume ∧ IsUnitDistFree A ∧ upperDensitySquareReal A = d} := rfl

end UpperDensities
end EuclideanGeometry
end
