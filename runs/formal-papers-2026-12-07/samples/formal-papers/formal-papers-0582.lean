public section

namespace Papers.arxiv_2310_16101

open NumericalAnalysis.FiniteVolume MeasureTheory

@[simp]
theorem mixedSlope1D_of_abs_le_one (α h : ℝ) (S : ℤ → ℝ) {i : ℤ} (hi : |i| ≤ 1) :
    mixedSlope1D α h S i = leastSquaresSlope1D α h S i := by simp [mixedSlope1D, hi]

end Papers.arxiv_2310_16101
end
