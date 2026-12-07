public section

namespace Papers.arxiv_2306_12644

open MeasureTheory Set

open scoped BigOperators InnerProductSpace Matrix

section DispatchUniquenessAndVI

theorem posDef_dispatchQuadHessian (M : MarketSpec) (hdt : 0 < M.dt)
    (hgen : ∀ k : Fin M.nK, 0 < M.genCostQuad k)
    (hmg : ∀ i : Fin M.nMG, 0 < M.mgCostquad i) : (dispatchQuadHessian M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact isSymm_dispatchQuadHessian M) fun x hx ↦ ?_
  obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hx; simp only [Pi.zero_apply] at hidx
  simp only [star_trivial, dotProduct, dispatchQuadHessian_def, Matrix.mulVec_diagonal]
  refine Finset.sum_pos' (fun a _ ↦ ?_) ⟨idx, Finset.mem_univ idx, ?_⟩
  · rcases a with ⟨t, k⟩ | ⟨i, t⟩
    · have := hgen k; have hcoef : 0 ≤ 2 * M.genCostQuad k * M.dt ^ 2 := by positivity
      simp only [dispatchQuadDiag_inl]; nlinarith [sq_nonneg (x (Sum.inl (t, k)))]
    · have := hmg i; have hcoef : 0 ≤ 2 * M.mgCostquad i * M.dt ^ 2 := by positivity
      simp only [dispatchQuadDiag_inr]; nlinarith [sq_nonneg (x (Sum.inr (i, t)))]
  · rcases idx with ⟨t, k⟩ | ⟨i, t⟩
    · have := mul_pos (mul_pos two_pos (hgen k)) (sq_pos_of_pos hdt)
      simp only [dispatchQuadDiag_inl]; nlinarith [sq_pos_of_ne_zero hidx]
    · have := mul_pos (mul_pos two_pos (hmg i)) (sq_pos_of_pos hdt)
      simp only [dispatchQuadDiag_inr]; nlinarith [sq_pos_of_ne_zero hidx]

end DispatchUniquenessAndVI
end Papers.arxiv_2306_12644
end
