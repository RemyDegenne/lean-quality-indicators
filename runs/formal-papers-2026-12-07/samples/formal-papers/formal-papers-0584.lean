@[expose] public section

open Matrix Polynomial

open scoped Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_08953

section Section41RealAndSelfPolar

theorem ex1_charPoly_eq_det (μ : ℝ) :
    (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      (ex1C2 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ * ex1C1).det = ex1CharPoly.eval μ := by
  rw [ex1C2_inv_mul_ex1C1_eq, ex1GenMat_def, ex1CharPoly_def, det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  simp; ring

end Section41RealAndSelfPolar
end Papers.arxiv_2403_08953
end
