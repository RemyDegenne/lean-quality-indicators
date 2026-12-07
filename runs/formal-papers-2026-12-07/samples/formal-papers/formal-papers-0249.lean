public section

namespace Papers.arxiv_2501_09435

open _root_.Matrix

section CanonicalFamilies

theorem isSignEquivalent_markovExchangeMatrix :
    IsSignEquivalent TauCeti.markovExchangeMatrix := by
  refine isSignEquivalent_of_forall_mutate (fun h0 ↦ ?_)
    (fun k ↦ Or.inr (TauCeti.matrixMutation_markovExchangeMatrix k))
    ⟨0, TauCeti.matrixMutation_markovExchangeMatrix 0⟩
  have h01 := congrFun (congrFun h0 0) 1
  revert h01; decide

end CanonicalFamilies
end Papers.arxiv_2501_09435
end
