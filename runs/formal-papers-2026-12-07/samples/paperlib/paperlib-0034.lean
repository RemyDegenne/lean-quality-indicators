public section

noncomputable section

open Filter Set MeasureTheory

open scoped Topology ContDiff NNReal Pointwise

namespace ContDiff

section PolyGrowth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_sub_le_two_pow_of_norm_fderiv_poly_growth {f : E → F} {C : ℝ} {q : ℕ}
    (hf : Differentiable ℝ f) (hC : 0 ≤ C)
    (hbound : ∀ z : E, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖ ^ q)) (x y : E) :
    ‖f x - f y‖ ≤ C * (1 + 2 ^ q * (‖x‖ ^ q + ‖y‖ ^ q)) * ‖x - y‖ := by
  have h2 : (‖x‖ + ‖y‖) ^ q ≤ 2 ^ q * (‖x‖ ^ q + ‖y‖ ^ q) :=
    (add_pow_le (norm_nonneg x) (norm_nonneg y) q).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le q 1))
        (add_nonneg (pow_nonneg (norm_nonneg x) q) (pow_nonneg (norm_nonneg y) q)))
  exact (norm_sub_le_of_norm_fderiv_poly_growth hf hC hbound x y).trans (by gcongr)

end PolyGrowth
end ContDiff
end
end
