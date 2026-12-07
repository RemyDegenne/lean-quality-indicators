public section

open MeasureTheory ProbabilityTheory Filter Finset

open scoped Topology RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2605_14008

variable {Ω : Type*}

section PolyaUrn

@[simp]
theorem polyaProb_zero_zero (n : ℕ) : polyaProb n 0 0 = 1 := by
  simp [polyaProb, polyaNumerator, polyaDenominator]

end PolyaUrn
end Papers.arxiv_2605_14008
end
