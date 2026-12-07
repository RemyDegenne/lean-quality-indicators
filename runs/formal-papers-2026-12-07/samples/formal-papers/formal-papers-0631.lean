public section

open Filter MeasureTheory Set

open scoped ENNReal Topology

namespace Papers.arxiv_2211_02312

section UnitBallAndMeasure

theorem scaledRandomCoveringCdf_nonneg (d n : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    0 ≤ scaledRandomCoveringCdf d n X t :=
  measureReal_nonneg

end UnitBallAndMeasure
end Papers.arxiv_2211_02312
end
