public section

open Matrix Polynomial

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2508_21200

section EigenmodeOperators

section DenomAlgebra

variable {N : Type*}

theorem qLLGSylvesterDenom_apply_ne_zero (kappa : ℝ) (lam : N → ℝ) (j ℓ : N) :
    qLLGSylvesterDenom kappa lam j ℓ ≠ 0 := by
  intro h; have hre := congr_arg Complex.re h
  rw [re_qLLGSylvesterDenom_apply, Complex.zero_re] at hre; exact one_ne_zero hre

end DenomAlgebra
end EigenmodeOperators
end Papers.arxiv_2508_21200
end
