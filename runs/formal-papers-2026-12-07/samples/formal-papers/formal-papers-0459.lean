@[expose] public section

namespace Papers.arxiv_2403_11437

open Set

open scoped InnerProductSpace NNReal

section NesterovFirst

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem nesterov_first_fix_stepsize_converge {f h : E → ℝ} {f' : E → E} {x₀ xm : E}
    [alg : NesterovFirst f h f' x₀] (minφ : IsMinOn (f + h) Set.univ xm) (k : ℕ) :
    f (alg.x (k + 1)) + h (alg.x (k + 1)) - f xm - h xm ≤
      2 * (alg.l : ℝ) / ((k : ℝ) + 2) ^ 2 * ‖x₀ - xm‖ ^ 2 := by
  have hgen :=
    nesterov_first_general_converge (alg := instNesterovFirstGeneralOfFixed (alg := alg)) minφ k
  change f (alg.x (k + 1)) + h (alg.x (k + 1)) - f xm - h xm ≤
    alg.γ k ^ 2 / (2 * alg.t k) * ‖x₀ - xm‖ ^ 2 at hgen
  rwa [gamma_sq_div_two_inv_eq alg.hl (alg.teq k) (alg.γeq k)] at hgen

end NesterovFirst
end Papers.arxiv_2403_11437
end
