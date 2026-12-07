public section

namespace Papers.arxiv_2307_07054

open Finset SimpleGraph

section SparseFixedLP

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable {ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

theorem zeroExtend_isLPFeasible {lp : TSPLPRelaxation G ιEq ιIneq}
    {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    {S_fix : Finset (Sym2 V)} (hS_fix : S_fix ⊆ H.edgeFinset)
    (hFix : ∀ T : Tour H, S_fix ⊆ T.edgeSet) {x : Sym2 V → ℝ}
    (hx : (lp.restrictSubgraphFixed hle S_fix hS_fix hFix).IsLPFeasible x) :
    lp.IsLPFeasible (zeroExtend H x) := by
  rcases hx with ⟨hbox, heq, hineq⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e _
    rw [zeroExtend_apply]
    split_ifs with heH
    · exact hbox e heH
    · norm_num
  · intro i
    rw [sum_mul_zeroExtend hle]
    exact heq (Sum.inl i)
  · intro j
    rw [sum_mul_zeroExtend hle]
    exact hineq j

end SparseFixedLP
end Papers.arxiv_2307_07054
end
