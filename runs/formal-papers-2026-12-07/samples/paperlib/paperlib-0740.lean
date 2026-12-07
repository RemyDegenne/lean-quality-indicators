@[expose] public section

universe u

namespace Semigroup

open RegularStarSemigroup

section FriendlyPairIdemEquiv

variable {S : Type u} [RegularStarSemigroup S]

@[simp, grind =] lemma friendlyPairEquivDIdempotent_swap {p₀ : projections S}
    (x : FriendlyPairD p₀) :
    friendlyPairEquivDIdempotent p₀ x.swap = (friendlyPairEquivDIdempotent p₀ x).starIdem :=
  DIdempotent.ext <| IdempotentPoset.ext <| by
    simp only [DIdempotent.coe_starIdem, friendlyPairEquivDIdempotent_apply_val,
      FriendlyPairD.swap_fst, FriendlyPairD.swap_snd, star_mul, x.1.1.2.1.2, x.1.2.2.1.2]

end FriendlyPairIdemEquiv
end Semigroup
end
