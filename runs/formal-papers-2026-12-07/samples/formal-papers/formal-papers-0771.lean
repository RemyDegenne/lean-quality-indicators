@[expose] public section

open scoped Quandles Finset

namespace Papers.arxiv_2405_11660

namespace CycleDecomposition

variable {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q] {hconn : Rack.IsConnected Q}
  (d : CycleDecomposition Q hconn)

@[simp, grind =] theorem mem_cycleUnion_iff
    {S : Finset (Fin (Quandle.profile Q hconn).length)} {x : Q} :
    x ∈ d.cycleUnion S ↔ ∃ s ∈ S, x ∈ d.cycleSet s :=
  Finset.mem_biUnion

end CycleDecomposition
end Papers.arxiv_2405_11660
end
