public section

open scoped Real InnerProductSpace EuclideanSpace

open EuclideanGeometry Set Filter Topology

namespace Papers.arxiv_2410_12083

section InsideZero

theorem insideZeroCurve_eval_one (x0 t : ℝ) :
    (insideZeroCurve x0).eval t 1 = 0 := by
  rw [CubicBezier.eval_coord_one]
  simp only [insideZeroCurve, mkPt_one]; ring

end InsideZero
end Papers.arxiv_2410_12083
end
