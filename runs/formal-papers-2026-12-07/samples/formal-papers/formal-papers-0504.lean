public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate

theorem ccl20_row2_erratum_counterexample :
    let printed : ComplexCl 2 0 := (2⁻¹ : ℂ) • (1 + Complex.I • complexGen 2 0 0)
    printed ≠ ccl20T * 1 * ccl20T ∧ ¬ IsIdempotentElem printed := by
  intro printed
  have h00 : ccl20AlgEquiv printed 0 0 = (2⁻¹ : ℂ) * (1 + Complex.I) := by
    rw [map_smul, map_add, map_one, map_smul, ccl20AlgEquiv_gen.1]
    simp [matE_apply]
  refine ⟨fun h ↦ ?_, fun hidem ↦ ?_⟩
  · have heq := congrArg (fun x ↦ ccl20AlgEquiv x 0 0) h
    rw [ccl20_corner_basis.2, h00] at heq
    have him := congrArg Complex.im heq
    simp [matE_apply] at him
  · have hsq := congrArg (fun x ↦ ccl20AlgEquiv x 0 0) hidem.eq
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two] at hsq
    have h01 : ccl20AlgEquiv printed 0 1 = 0 := by
      rw [map_smul, map_add, map_one, map_smul, ccl20AlgEquiv_gen.1]
      simp [matE_apply]
    have h10 : ccl20AlgEquiv printed 1 0 = 0 := by
      rw [map_smul, map_add, map_one, map_smul, ccl20AlgEquiv_gen.1]
      simp [matE_apply]
    rw [h00, h01, h10, mul_zero, add_zero] at hsq
    have hre := congrArg Complex.re hsq
    simp at hre

end Papers.arxiv_2412_14677
end
