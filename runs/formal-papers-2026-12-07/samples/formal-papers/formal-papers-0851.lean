public section

noncomputable section

namespace Papers.arxiv_2610_29466

open Finset Matrix MeasureTheory ProbabilityTheory Set

open scoped ENNReal

open scoped Matrix.Norms.L2Operator

section CRDefinitions

theorem rowNormProdSum_nonneg {N L M : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) : 0 ≤ rowNormProdSum A B :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end CRDefinitions
end Papers.arxiv_2610_29466
end
end
