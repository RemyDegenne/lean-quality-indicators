public section

namespace Papers.arxiv_2604_27971

open scoped Matrix InnerProductSpace

section ConvergenceBounds

variable {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (b x₀ : EuclideanSpace ℂ (Fin N))
  (P : ℕ → EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N))

theorem norm_fgmresResidual_half {m : ℕ}
    (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ 1 / 2) :
    ‖fgmresResidual A b x₀ P m‖ ≤
      ‖fgmresResidual A b x₀ P 0‖ * (1 / 2 : ℝ) ^ ((m : ℝ) / 2) / Real.sqrt (m + 1) := by
  have h := norm_fgmresResidual_le_cheb_bound A b x₀ P (by norm_num) (le_refl _) hrP
  have harg : (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  rw [harg, Polynomial.Chebyshev.U_eval_one, ← mul_div_assoc] at h
  exact_mod_cast h

end ConvergenceBounds
end Papers.arxiv_2604_27971
end
