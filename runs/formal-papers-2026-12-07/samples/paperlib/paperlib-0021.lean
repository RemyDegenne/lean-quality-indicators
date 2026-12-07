@[expose] public section

section OrdinalRankOfWellFoundedOrder

universe u

namespace Order

variable {A B : Type u} [Preorder A] [WellFoundedLT A] [Preorder B] [WellFoundedLT B]

theorem posetRank_eq_of_orderIso (e : A ≃o B) :
    posetRank A = posetRank B :=
  le_antisymm (posetRank_le_of_strictMono e.strictMono)
    (posetRank_le_of_strictMono e.symm.strictMono)

end Order
end OrdinalRankOfWellFoundedOrder
end
