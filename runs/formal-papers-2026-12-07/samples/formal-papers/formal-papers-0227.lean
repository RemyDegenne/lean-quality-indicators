public section

open Filter MeasureTheory Set

open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2507_09808

theorem convex_closedConvexHull (S : Set Plane2) : Convex ℝ (closedConvexHull S) :=
  _root_.convex_closedConvexHull (𝕜 := ℝ) (E := Plane2) (s := S)

end Papers.arxiv_2507_09808
end
