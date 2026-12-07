public section

namespace Papers.arxiv_2104_05454

open SimpleGraph

section ConnectedPartition

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem isConnectedPartition_def (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V)) :
    IsConnectedPartition G P = ∀ S ∈ P.parts, (G.induce (S : Set V)).Connected := by
  rw [IsConnectedPartition]

end ConnectedPartition
end Papers.arxiv_2104_05454
end
