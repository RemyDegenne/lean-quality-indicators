@[expose] public section

open scoped Matrix

namespace Optimization.SumOfSquares

open MvPolynomial

section HessianCovarianceAndPreservation

variable {σ τ R : Type*}

theorem isSumSq_linearSubstRectOfLinearEquiv_iff [Fintype σ] [Fintype τ] [CommSemiring R]
    (T : (τ → R) ≃ₗ[R] (σ → R)) (p : MvPolynomial σ R) :
    IsSumSq (linearSubstRectOfLinearEquiv T p) ↔ IsSumSq p :=
  ⟨fun h ↦ by
    have h' := isSumSq_map (linearSubstRectOfLinearEquiv T).symm.toRingHom h
    change IsSumSq
      ((linearSubstRectOfLinearEquiv T).symm (linearSubstRectOfLinearEquiv T p)) at h'
    rwa [AlgEquiv.symm_apply_apply] at h',
   fun h ↦ isSumSq_map (linearSubstRectOfLinearEquiv T).toRingHom h⟩

end HessianCovarianceAndPreservation
end Optimization.SumOfSquares
end
