public section

open Filter MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_13905

theorem rademacherQFiveHalves_toProb :
    rademacherQFiveHalves.toProb = idealRademacherProb := by
  rw [rademacherQFiveHalves, idealRademacherQSpace_toProb]

end Papers.arxiv_2303_13905
end
