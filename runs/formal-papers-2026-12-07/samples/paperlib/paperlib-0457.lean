public section

open scoped Finset

namespace TauCeti.PDCode

open Equiv Equiv.Perm

section GoodDartsAndCutSubmodularity

theorem mem_posGoodDarts {n : ℕ} {D : PDCode n} {rD h : Fin (4 * n)} :
    h ∈ posGoodDarts D rD ↔
      D.rootedOrientation rD h = true ∧
        D.crossingIndex h ≠ D.crossingIndex rD ∧
        D.crossingIndex (D.edgePair.val h) ≠ D.crossingIndex rD :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ h))

end GoodDartsAndCutSubmodularity
end TauCeti.PDCode
end
