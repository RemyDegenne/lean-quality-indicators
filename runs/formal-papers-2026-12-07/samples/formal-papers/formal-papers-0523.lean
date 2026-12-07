public section

noncomputable section

namespace Papers.arxiv_2502_10647

open Real Set Filter MeasureTheory

open scoped Topology ContDiff

theorem hasCompactSupport_classicBump : HasCompactSupport classicBump :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (by rw [support_classicBump]; exact Ioo_subset_Icc_self)

end Papers.arxiv_2502_10647
end
end
