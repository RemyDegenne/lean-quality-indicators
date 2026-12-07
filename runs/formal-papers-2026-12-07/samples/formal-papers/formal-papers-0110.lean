public section

namespace Papers.arxiv_2402_18851

open Filter PaperLib Topology

section LinearizationBlocks

theorem IsStepMIP.eq_one_iff_le {M ε a h : ℝ}
    (hε : 0 < ε) (hh : Optimization.IsBinary h) (hstep : IsStepMIP M ε a h) :
    h = 1 ↔ ε ≤ a :=
  ((isStepMIP_iff_satisfiesLowerBigM M ε a h).mp hstep).eq_one_iff_le_of_pos hε hh

end LinearizationBlocks
end Papers.arxiv_2402_18851
end
