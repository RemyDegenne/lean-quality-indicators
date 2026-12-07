@[expose] public section

open MeasureTheory Filter Asymptotics

open scoped Real Topology FourierTransform SchwartzMap BigOperators ContDiff Matrix

namespace Automorphic.AdelicMatrixZeta

section MatrixLatticePoisson

theorem tsum_tensorMatrixSchwartz_add_intMatrixCast {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    (∑' γ : Matrix (Fin n) (Fin n) ℤ, tensorMatrixSchwartz Φ (X + intMatrixCast γ)) =
      ∑' γ : Matrix (Fin n) (Fin n) ℤ,
        tensorMatrixSchwartz (tensorMatrixFourier Φ) (intMatrixCast γ) *
          Complex.exp (2 * Real.pi * Complex.I * ((intMatrixCast γ * X).trace : ℂ)) := by
  have hlhs : (∑' γ : Matrix (Fin n) (Fin n) ℤ, tensorMatrixSchwartz Φ (X + intMatrixCast γ)) =
        ∏ i : Fin n, ∏ j : Fin n, ∑' m : ℤ, Φ i j (X i j + (m : ℝ)) := by
    simpa only [one_smul, one_mul] using tsum_tensorMatrixSchwartz_add_smul_eq_prod Φ X zero_lt_one
  rw [hlhs]
  have h1d : ∀ i j : Fin n, (∑' m : ℤ, Φ i j (X i j + (m : ℝ))) =
        ∑' m : ℤ, tensorMatrixFourier Φ j i (m : ℝ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (X i j : ℂ)) := by
    intro i j
    rw [SchwartzMap.tsum_eq_tsum_fourier (Φ i j) (X i j)]
    refine tsum_congr fun m ↦ ?_
    rw [fourier_coe_apply, Complex.ofReal_one, div_one, ← tensorMatrixFourier_apply]
  simp_rw [h1d]
  rw [Finset.prod_comm]
  have hdual_sum : ∀ i j : Fin n, Summable (fun m : ℤ ↦ ‖tensorMatrixFourier Φ i j (m : ℝ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (X j i : ℂ))‖) := by
    intro i j
    have hexp_norm : ∀ m : ℤ,
        ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (X j i : ℂ))‖ = 1 := by
      intro m
      have hre : (2 * Real.pi * Complex.I * (m : ℂ) * (X j i : ℂ)).re = 0 := by
        have hrew : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (X j i : ℂ) =
            ((2 * Real.pi * (m : ℝ) * X j i : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [hrew, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    simp_rw [norm_mul, hexp_norm, mul_one]
    simpa only [zero_add, one_mul] using
      summable_norm_schwartz_add_mul_int (tensorMatrixFourier Φ i j) 0 zero_lt_one
  rw [← (summable_norm_and_tsum_matrix_prod (fun i j m ↦ tensorMatrixFourier Φ i j (m : ℝ) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (X j i : ℂ))) hdual_sum).2]
  refine tsum_congr fun γ ↦ ?_
  have hsplit_prod : (∏ i : Fin n, ∏ j : Fin n, tensorMatrixFourier Φ i j (γ i j : ℝ) *
            Complex.exp (2 * Real.pi * Complex.I * (γ i j : ℂ) * (X j i : ℂ))) =
        (∏ i : Fin n, ∏ j : Fin n, tensorMatrixFourier Φ i j (intMatrixCast γ i j)) *
          ∏ i : Fin n, ∏ j : Fin n,
            Complex.exp (2 * Real.pi * Complex.I * (γ i j : ℂ) * (X j i : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    rfl
  rw [hsplit_prod, ← tensorMatrixSchwartz_def]
  congr 1
  have hexp_prod : (∏ i : Fin n, ∏ j : Fin n,
          Complex.exp (2 * Real.pi * Complex.I * (γ i j : ℂ) * (X j i : ℂ))) =
        Complex.exp (∑ i : Fin n, ∑ j : Fin n,
          2 * Real.pi * Complex.I * (γ i j : ℂ) * (X j i : ℂ)) := by
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ (Complex.exp_sum _ _).symm
  rw [hexp_prod]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, intMatrixCast_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end MatrixLatticePoisson
end Automorphic.AdelicMatrixZeta
end
