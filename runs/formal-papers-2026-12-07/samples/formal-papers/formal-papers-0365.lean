@[expose] public section

noncomputable section

open Filter MeasureTheory Set

open scoped Real Topology

namespace Papers.arxiv_2409_07954

theorem fst_pos_and_circleParam_mem_Icc_of_mem_closedLens_diff_zero {c₂ c₁ : ℝ} {x : ℝ × ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hx : x ∈ closedLens c₂ c₁ \ {(0, 0)}) :
    0 < x.1 ∧ c₂ ≤ circleParam x ∧ circleParam x ≤ c₁ :=
  (mem_closedLens_diff_zero_iff hc₂ hc).mp hx

end Papers.arxiv_2409_07954
end
end
