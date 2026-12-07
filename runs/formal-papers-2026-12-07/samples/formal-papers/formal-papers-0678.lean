public section

namespace Papers.arxiv_2106_03409

open scoped Finset

open SimpleGraph

section ClassicalAssignment

variable {V : Type*} [Fintype V]

theorem AsgnEquitableSol.card_fiber_toColoring {G : SimpleGraph V} {p : ℕ}
    (sol : AsgnEquitableSol G p) (i : Fin (Fintype.card V)) :
    (#(sol.toColoring.fiber i) : ℤ) = ∑ v : V, sol.x v i :=
  card_fiber_coloringOfBinary _ _ _ _ _ (fun hadj j ↦ sub_nonpos.mpr (sol.asgn2 hadj j)) i

end ClassicalAssignment
end Papers.arxiv_2106_03409
end
