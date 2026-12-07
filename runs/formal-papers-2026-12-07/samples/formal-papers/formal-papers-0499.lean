public section

namespace Papers.arxiv_2210_14003

open Finset Matrix

section Theorem3Eq17

theorem theorem3_eq17_block_ne {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    votingPreDiag vp ≠ queueIdleDiag (3 * vp.L) vp.μ vp.θ := by
  have h00 := theorem3_eq17_block_entry00_ne hvp
  intro h
  apply h00.2.2
  have hi0 := congrFun (congrFun h ⟨0, by have := hvp.2.2.2.2.2.2.2.1; omega⟩)
    ⟨0, by have := hvp.2.2.2.2.2.2.2.1; omega⟩
  exact hi0

end Theorem3Eq17
end Papers.arxiv_2210_14003
end
