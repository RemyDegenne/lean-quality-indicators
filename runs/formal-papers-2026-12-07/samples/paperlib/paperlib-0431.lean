@[expose] public section

universe v u

namespace CategoryTheory

open Category Limits ZeroObject Preadditive

attribute [local instance] Limits.HasFiniteBiproducts.of_hasFiniteProducts

section AbelianClosure

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞]

section RankTorsionFreeClosure

variable {rk : 𝒞 → ℕ}

variable [IsShortExactAdditive rk]

theorem IsRankTorsionFree.rk_pos_iff_not_isZero {E : 𝒞} (hE : IsRankTorsionFree rk E) :
    0 < rk E ↔ ¬ Limits.IsZero E := by rw [← hE.rk_eq_zero_iff_isZero]; omega

end RankTorsionFreeClosure
end AbelianClosure
end CategoryTheory
end
