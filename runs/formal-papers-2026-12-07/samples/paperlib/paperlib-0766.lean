@[expose] public section

namespace Order

open Set OrderDual

section ThinAndFlip

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

theorem chainFlipEquiv_def {l₁ l₂ : List P} :
    ChainFlipEquiv l₁ l₂ ↔ Relation.ReflTransGen ChainFlipStep l₁ l₂ := Iff.rfl

end ThinAndFlip
end Order
end
