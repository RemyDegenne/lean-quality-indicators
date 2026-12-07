public section

open Finset Function Relation

namespace Digraph

section SingleArcCyclePath

theorem ismCount_directedCycle {m : ℕ} (hm : 1 ≤ m) {U : Type*} (G : Digraph U) :
    (directedCycle m).ismCount G = m * (directedCycle m).subdigraphCount G := by
  rw [← subdigraphCount_mul_autCount_eq_ismCount, autCount_directedCycle hm, mul_comm]

end SingleArcCyclePath
end Digraph
end
