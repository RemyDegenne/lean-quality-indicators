public section

open scoped TensorProduct nonZeroDivisors

open AlgebraicGeometry CategoryTheory Matrix

section JacobianCotangentPresentation

namespace MvPolynomial

variable {K σ ι : Type*} [CommRing K]

section KaehlerAndDuality

variable [Fintype σ]

@[simp, grind =] theorem kaehlerBaseChangeEquiv_symm_apply (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (v : σ → L) :
    (kaehlerBaseChangeEquiv (K := K) L).symm v =
      ∑ j : σ, v j ⊗ₜ[MvPolynomial σ K] KaehlerDifferential.D K (MvPolynomial σ K) (X j) := by
  rw [kaehlerBaseChangeEquiv_def, Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kaehlerBaseChangeBasis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end KaehlerAndDuality
end MvPolynomial
end JacobianCotangentPresentation
end
