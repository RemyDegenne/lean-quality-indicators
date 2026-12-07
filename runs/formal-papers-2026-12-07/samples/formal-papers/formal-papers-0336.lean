public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp

open scoped ENNReal Function Kronecker Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_03385

section ProcessDefs

theorem varIsolTerm_def {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    varIsolTerm A Φ₀ ε n ω =
      Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω) -
        Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω) (varStateArray A Φ₀ ε n n ω) := by rfl

end ProcessDefs
end Papers.arxiv_2211_03385
end
