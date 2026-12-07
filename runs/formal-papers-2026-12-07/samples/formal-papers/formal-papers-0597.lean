public section

namespace Papers.arxiv_2309_15573

open EuclideanGeometry MeasureTheory Polygon Set

open scoped Real EuclideanGeometry Pointwise Topology

section DerivativePhiRoots

@[simp, grind =] theorem rootAngle_apply (num den : ℝ) :
    rootAngle num den =
      if den = 0 then π / 2
      else if 0 ≤ num / den then Real.arctan (num / den)
      else π + Real.arctan (num / den) := by rfl

end DerivativePhiRoots
end Papers.arxiv_2309_15573
end
