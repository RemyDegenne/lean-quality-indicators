public section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2204_08213

@[simp] theorem sefdmCarrierMatrixZeroIndexed_apply (N : ℕ) (α : ℝ) (k n : Fin N) :
    sefdmCarrierMatrixZeroIndexed N α k n = (1 / Real.sqrt N : ℂ) *
      Complex.exp (Complex.I * (2 * Real.pi * α * ((k.1 : ℝ) * (n.1 : ℝ)) / N)) := by rfl

end Papers.arxiv_2204_08213
end
