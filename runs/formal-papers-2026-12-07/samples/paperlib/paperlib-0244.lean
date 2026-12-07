@[expose] public section

namespace Polygon

open Set Metric MeasureTheory

open scoped Pointwise

theorem reflexQuadrant_def : reflexQuadrant = {y | y 0 < 0 ∨ y 1 < 0} := rfl

end Polygon
end
