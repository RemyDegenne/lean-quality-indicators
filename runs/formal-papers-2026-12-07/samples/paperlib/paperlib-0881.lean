public section

open Finset

open scoped BigOperators

namespace SimpleGraph

section ChristofidesAndConjectures

@[simp, grind =] theorem alonSpencerIntersectingConjecture_iff :
    AlonSpencerIntersectingConjecture ↔ ∃ ε : ℝ, 0 < ε ∧
      ∀ (m : ℕ) (H : SimpleGraph (Fin m)), ¬ H.IsStarForest →
        ∀ (t : ℕ) (ℱ : Finset (SimpleGraph (Fin t))),
          H.IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin t))) →
            (#ℱ : ℝ) < (1 / 2 - ε) * 2 ^ t.choose 2 := by rfl

end ChristofidesAndConjectures
end SimpleGraph
end
