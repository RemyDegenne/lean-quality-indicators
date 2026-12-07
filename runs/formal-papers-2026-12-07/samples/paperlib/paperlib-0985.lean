public section

namespace Finset

section ExtremalFunction

theorem exists_isCoverFree_card_eq_coverFreeMax (n r : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), ℱ.IsCoverFree r ∧ ℱ.card = coverFreeMax n r :=
  Nat.sSup_mem (coverFreeMax_set_nonempty n r) (coverFreeMax_set_bddAbove n r)

end ExtremalFunction
end Finset
end
