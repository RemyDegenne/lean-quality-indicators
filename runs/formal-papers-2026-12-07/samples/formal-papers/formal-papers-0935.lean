public section

namespace Papers.arxiv_2307_07054

open Finset SimpleGraph

section EdgeWitnessFamily

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem isEliminatedEdge_of_isEdgeWitnessFamily {d : Sym2 V → ℝ} {e : Sym2 V}
    {Q : Finset (Finset (Sym2 V))} (hQ : IsEdgeWitnessFamily G e Q)
    (hInc : ∀ F ∈ Q, IsIncompatible G d F) :
    IsEliminatedEdge G d e := by
  rw [isEliminatedEdge_iff]
  intro T hT heT
  obtain ⟨F, hFQ, hFT⟩ := hQ.exists_subset_tour T heT
  exact isIncompatible_iff.mp (hInc F hFQ) T hT hFT

end EdgeWitnessFamily
end Papers.arxiv_2307_07054
end
