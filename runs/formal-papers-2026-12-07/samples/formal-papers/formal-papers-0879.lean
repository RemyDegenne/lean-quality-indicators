public section

noncomputable section

open Set

open scoped Matrix.Norms.Frobenius InnerProductSpace Pointwise ComplexConjugate

section MatrixDecls

open Matrix

namespace Papers.arxiv_2504_05481

namespace Matrix

section PhaseNormalization

theorem det_phaseNormalizedTwo (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (phaseNormalizedTwo A).det =
      -((‖(A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ : ℝ) : ℂ) := by
  set B : Matrix (Fin 2) (Fin 2) ℂ := A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [phaseNormalizedTwo_def, det_smul, Fintype.card_fin]
  have hexp_sq : Complex.exp (Complex.I * tracelessPhaseAngle A) ^ 2 =
      -Complex.exp (-Complex.I * B.det.arg) := by
    rw [sq, ← Complex.exp_add, tracelessPhaseAngle_def]
    have hexp_arg : Complex.I * (((Real.pi - B.det.arg) / 2 : ℝ) : ℂ) +
        Complex.I * (((Real.pi - B.det.arg) / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I + (-Complex.I * (B.det.arg : ℂ)) := by push_cast; ring
    rw [hexp_arg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  have hpolar : B.det = (‖B.det‖ : ℂ) * Complex.exp (Complex.I * B.det.arg) := by
    have h := (Complex.norm_mul_exp_arg_mul_I B.det).symm
    rwa [mul_comm _ Complex.I] at h
  calc Complex.exp (Complex.I * tracelessPhaseAngle A) ^ 2 * B.det
      = -Complex.exp (-Complex.I * B.det.arg) *
          ((‖B.det‖ : ℂ) * Complex.exp (Complex.I * B.det.arg)) := by
        rw [hexp_sq]; exact congrArg _ hpolar
    _ = -(‖B.det‖ : ℂ) *
          (Complex.exp (-Complex.I * B.det.arg) * Complex.exp (Complex.I * B.det.arg)) := by ring
    _ = -((‖B.det‖ : ℝ) : ℂ) := by
        rw [← Complex.exp_add,
          show -Complex.I * (B.det.arg : ℂ) + Complex.I * (B.det.arg : ℂ) = 0 by ring,
          Complex.exp_zero, mul_one]

end PhaseNormalization
end Matrix
end Papers.arxiv_2504_05481
end MatrixDecls
end
end
