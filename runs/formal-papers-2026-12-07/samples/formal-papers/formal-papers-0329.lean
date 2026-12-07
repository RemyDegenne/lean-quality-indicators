@[expose] public section

noncomputable section

namespace Papers.arxiv_2109_04667

open Finset

section Observables

variable {nv nw : ℕ}

theorem totalFiringRate_def [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    totalFiringRate g c p = g.dw * ∑ j : Fin (nw + 1), firingRate g c p j := rfl

end Observables
end Papers.arxiv_2109_04667
end
end
