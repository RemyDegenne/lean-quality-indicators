public section

namespace Papers.arxiv_2508_04137

open SimpleGraph

open scoped Matrix Polynomial Kronecker InnerProductSpace

section OddCycleDistanceSpectrum

theorem cycleDistEigval_def (n j : ℕ) :
    cycleDistEigval n j =
      2 * ∑ k ∈ Finset.Icc 1 (n / 2),
        (k : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) * (k : ℝ) / (n : ℝ)) :=
  rfl

end OddCycleDistanceSpectrum
end Papers.arxiv_2508_04137
end
