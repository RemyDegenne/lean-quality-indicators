public section

open scoped BigOperators

namespace Papers.arxiv_2304_14141

section GeometricProgressions

theorem IsSignedPowTwoFinset.card_eq {n r : ℕ} {B : Finset (ZMod n)} {b : ZMod n}
    (h : IsSignedPowTwoFinset n r B b) : B.card = r :=
  IsSignedPowTwoMultiset.card_eq h

end GeometricProgressions
end Papers.arxiv_2304_14141
end
