public section

namespace Papers.arxiv_2504_09661

open Real Complex Filter MeasureTheory ProbabilityTheory

open scoped Matrix Topology

theorem fourierPhase_pow (L : ℕ) (k : ℤ) (n : ℕ) :
    fourierPhase L k ^ n = fourierPhase L ((n : ℤ) * k) := by
  rw [fourierPhase_def, fourierPhase_def, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

end Papers.arxiv_2504_09661
end
