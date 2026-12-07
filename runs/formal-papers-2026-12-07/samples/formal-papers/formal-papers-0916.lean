public section

noncomputable section

open Filter MeasureTheory Metric Polynomial Set Submodule Topology Hardy OperatorTheory TauCeti

open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right id_apply)

open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2309_08306

section PropZPlusW

theorem diskSpanA_add_one_eq_modelSpace {δ : ℝ} (hδ : 0 < δ) :
    diskSpanA δ (diskCirclePoly ![1]) =
      modelSpace (fourierLp (T := 1) ∞ 2 * diskExpInner δ) := by
  have hf2 : fLinf 1 ^ 2 = fLinf 2 := Lp.ext <| by
    filter_upwards [Lp.coeFn_mul (fLinf 1) (fLinf 1), coeFn_fourierLp (T := 1) ∞ 1,
      coeFn_fourierLp (T := 1) ∞ 2] with _ hm h1 h2
    rw [sq, hm, Pi.mul_apply, h1, h2, ← fourier_add]; norm_num
  rw [show diskCirclePoly ![1] = diskOneAddPow 1 by simp [diskOneAddPow_succ],
    diskSpanA_diskOneAddPow_eq_modelSpace 1 hδ, hf2]

end PropZPlusW
end Papers.arxiv_2309_08306
end
end
