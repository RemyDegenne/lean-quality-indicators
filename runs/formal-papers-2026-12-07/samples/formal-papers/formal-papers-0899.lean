public section

open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Frobenius Pointwise

namespace Papers.arxiv_2108_13782

theorem qpskWitnessH_def :
    qpskWitnessH =
      ![Matrix.of ![![1, Complex.I], ![Complex.I, -1]],
        Matrix.of ![![2, Complex.I], ![2 * Complex.I, -1]]] := by
  rfl

end Papers.arxiv_2108_13782
end
