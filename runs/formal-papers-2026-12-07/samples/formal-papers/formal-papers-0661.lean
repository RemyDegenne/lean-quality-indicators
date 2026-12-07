public section

noncomputable section

namespace Papers.arxiv_2011_06834

open GeneralizedTrig Real Filter Set MeasureTheory

open scoped Topology

theorem twoSixModulus_sq_lt_one : twoSixModulus ^ 2 = (2 + √3) / 4 ∧ twoSixModulus ^ 2 < 1 := by
  have hsq : twoSixModulus ^ 2 = (2 + √3) / 4 := by
    rw [twoSixModulus_def, sq_sqrt (by positivity)]
  exact ⟨hsq, by rw [hsq]; linarith [sqrt_three_bounds.2]⟩

end Papers.arxiv_2011_06834
end
end
