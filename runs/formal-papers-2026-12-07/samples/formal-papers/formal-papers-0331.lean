@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section DerivedConnectives

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

@[simp, grind =]
theorem conjList_cons_cons [Nonempty P] (φ ψ : HplFormula P N₁ N₂)
    (tl : List (HplFormula P N₁ N₂)) :
    conjList (φ :: ψ :: tl) = and φ (conjList (ψ :: tl)) := rfl

end DerivedConnectives
end HplFormula
end Papers.arxiv_2210_09630
end
