public section

namespace Papers.arxiv_2508_04370

open scoped Matrix

section ActiveBounds

theorem IsActivePrimalFeasible.mulVec_eq {m n : Type*} [Fintype n]
    {L U : Finset n} {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsActivePrimalFeasible L U A b l u x xl xu) : A *ᵥ x = b :=
  h.1

end ActiveBounds
end Papers.arxiv_2508_04370
end
