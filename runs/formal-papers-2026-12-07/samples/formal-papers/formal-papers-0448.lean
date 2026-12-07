public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp

open scoped ENNReal Function Kronecker Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_03385

section VarianceDecomposition

theorem vec_varEmpCovPre_eq_inv_mulVec {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    {n : ℕ} (hB : IsUnit (1 - A n ⊗ₖ A n)) (ω : Ω) :
    (varEmpCovPre A Φ₀ ε n ω).vec =
      (1 - A n ⊗ₖ A n)⁻¹.mulVec (varIsolTerm A Φ₀ ε n ω).vec +
        ((1 - A n ⊗ₖ A n)⁻¹ * ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ A n)).mulVec
          (varMartTerm A Φ₀ ε n ω).vec +
        ((1 - A n ⊗ₖ A n)⁻¹ * (A n ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))).mulVec
          (varMartTerm A Φ₀ ε n ω)ᵀ.vec +
        (1 - A n ⊗ₖ A n)⁻¹.mulVec (varNoiseCov p ε n ω).vec := by
  let B : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ := 1 - A n ⊗ₖ A n
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hlin := congrArg B⁻¹.mulVec (one_sub_kronecker_mulVec_vec_varEmpCovPre A Φ₀ ε n ω)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hdet, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add] at hlin
  simpa only [B, Matrix.mulVec_mulVec] using hlin

end VarianceDecomposition
end Papers.arxiv_2211_03385
end
