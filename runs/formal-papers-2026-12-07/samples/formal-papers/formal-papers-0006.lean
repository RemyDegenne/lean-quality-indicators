@[expose] public section

noncomputable section

open Finset Filter Set Topology PaperLib PaperLib.Optimization.FirstOrder

open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_06806

section ExplicitToImplicit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem eq_add_smul_grad_iff_eq_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ}
    {gf : H → H} (hf : TauCeti.HasLipschitzGrad L f gf) {α : ℝ} (hα : 0 < α) (hαL : α * L < 1)
    (y z : H) :
    y = z + α • gf z ↔ z = y - α • ∇ (moreauEnv f α) y := by
  rw [← moreauProx_eq_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad hf hα hαL y,
    eq_moreauProx_iff_isMinOn_moreauObj_of_hasLipschitzGrad hf hα hαL]
  obtain ⟨hwc, -, -⟩ := isWeaklyConvex_and_pos_of_hasLipschitzGrad hf hα hαL
  have hobj_conv : ConvexOn ℝ univ (moreauObj f α y) := by
    have hshift : ConvexOn ℝ univ (fun w : H ↦ f w + (L / 2) * ‖w‖ ^ 2) :=
      NonsmoothOptimization.isWeaklyConvex_iff.1 hwc
    have hrem : ConvexOn ℝ univ
        (fun w : H ↦ (1 / (2 * α)) * ‖w - y‖ ^ 2 - (L / 2) * ‖w‖ ^ 2) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      rw [norm_convex_combo_sub_sq u v y ha hb hab, norm_convex_combo_sq u v ha hb hab]
      have hcoef : 0 ≤ 1 / (2 * α) - L / 2 := by
        have : L < 1 / α := (lt_div_iff₀' hα).2 hαL
        linarith [show (1 / α) / 2 = 1 / (2 * α) by ring]
      have hnn : 0 ≤ (1 / (2 * α) - L / 2) * (a * b * ‖u - v‖ ^ 2) :=
        mul_nonneg hcoef (by positivity)
      linarith
    convert hshift.add hrem using 1
    ext w
    simp only [Pi.add_apply, moreauObj_apply]
    ring
  have hobj_grad : ∀ w, HasGradientAt (moreauObj f α y) (gf w + (1 / α) • (w - y)) w := fun w ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.2 (hasFDerivAt_moreauObj hα y w (hf.hasFDerivAt w))
  rw [isMinOn_iff_gradient_eq_zero_of_convexOn hobj_conv hobj_grad z]
  constructor
  · intro hy
    have hzy : z - y = -(α • gf z) := by rw [hy]; abel
    rw [hzy, smul_neg, smul_smul, one_div_mul_cancel hα.ne', one_smul, add_neg_cancel]
  · intro h0
    have hgf : gf z = -((1 / α) • (z - y)) := eq_neg_of_add_eq_zero_left h0
    rw [hgf, smul_neg, smul_smul, mul_one_div_cancel hα.ne', one_smul]
    abel

end ExplicitToImplicit
end Papers.arxiv_2301_06806
end
end
