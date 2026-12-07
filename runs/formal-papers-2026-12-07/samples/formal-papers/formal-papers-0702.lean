@[expose] public section

namespace Papers.arxiv_2308_08426

open PaperLib

open scoped Gradient RealInnerProductSpace Topology

section RelaxedInverseBarrier

theorem strictAnti_relaxedInvBarrier {α : ℝ} (hα : 0 < α) :
    StrictAnti (relaxedInvBarrier α) := by
  refine strictAnti_of_deriv_neg fun ζ ↦ ?_
  rw [(hasDerivAt_relaxedInvBarrier hα ζ).deriv, relaxedInvBarrierDeriv]
  split_ifs with h
  · exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (lt_of_lt_of_le hα h))
  · have hlt : ζ < α := lt_of_not_ge h
    linarith [div_neg_of_neg_of_pos (show (-1 : ℝ) < 0 by norm_num) (sq_pos_of_pos hα),
      div_neg_of_neg_of_pos (show 2 * (ζ - α) < 0 by linarith) (pow_pos hα 3)]

end RelaxedInverseBarrier
end Papers.arxiv_2308_08426
end
