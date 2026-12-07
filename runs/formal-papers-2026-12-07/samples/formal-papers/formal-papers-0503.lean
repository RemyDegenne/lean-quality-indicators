public section

open scoped PowerSeries

namespace Papers.arxiv_2403_13937

@[simp] theorem constantCoeff_geomVarSeries (k : ℕ) (i : Fin k) :
    PowerSeries.constantCoeff (geomVarSeries k i) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_geomVarSeries, pow_zero]

end Papers.arxiv_2403_13937
end
