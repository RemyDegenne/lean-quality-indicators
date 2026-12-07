public section

namespace Papers.arxiv_2302_02138

open scoped PowerSeries

section GeneratingSeries

@[simp]
theorem coeff_genD2 (n : ℕ) : PowerSeries.coeff n genD2 = shallitDiff2 n := by
  rw [genD2_def, coeff_one_sub_X_mul, shallitDiff2_def]
  simp only [coeff_genR2]

end GeneratingSeries
end Papers.arxiv_2302_02138
end
