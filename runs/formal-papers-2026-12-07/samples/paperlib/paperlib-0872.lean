public section

namespace PaperLib.Computability.Circuit.ReadKBranchingProgram

open Cslib.BranchingPrograms

universe u v w

section NBPBasics

variable {ι : Type u} {α : Type v}

@[simp, grind =]
theorem nbpWiresAt_node_castSucc {n : ℕ} (P : NBP ι α n) (wires : List (NBP.Wire ι α n))
    (u : Fin n) : nbpWiresAt (P.node wires) u.castSucc = nbpWiresAt P u := by
  simp [nbpWiresAt]

end NBPBasics
end PaperLib.Computability.Circuit.ReadKBranchingProgram
end
