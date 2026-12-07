public section

open scoped BigOperators InnerProductSpace

namespace QuantumInformation

section GatesAndRotations

lemma inner_pauliRotOp_left {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    {G : H →ₗ[ℂ] H} (hsymm : G.IsSymmetric) (θ : ℝ) (ψ φ : H) :
    ⟪pauliRotOp G θ ψ, φ⟫_ℂ = ⟪ψ, pauliRotOp G (-θ) φ⟫_ℂ := by
  have hcos : starRingEnd ℂ (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hsin : starRingEnd ℂ (Complex.sin (θ : ℂ)) = Complex.sin (θ : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  simp only [pauliRotOp_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, map_mul, Complex.conj_I, hcos, hsin,
    hsymm ψ φ]
  ring

end GatesAndRotations
end QuantumInformation
end
