public section

namespace Papers.arxiv_2304_07161

open Optimization

noncomputable section

section ProblemFeasibility

variable (d : CellFreeDimensions) (c : ChannelStatistics d)

@[simp] theorem isFeasibleSEApproxBase_iff (p0 p : SEPenaltyPoint d) :
    IsFeasibleSEApproxBase d c p0 p ↔
      IsFeasibleRelaxedBase c p.x ∧ IsNonnegAux p.aux ∧
      IsUplinkAuxApproxFeasible p0.x p.x p0.aux p.aux ∧
      (∀ k, dlSEMinorant d c p0.x p.x k ≥ p.qDL k) ∧
      (∀ l, ulSEMinorant d c p0.aux p.aux l ≥ p.qUL l) := by rfl

end ProblemFeasibility
end
end Papers.arxiv_2304_07161
end
