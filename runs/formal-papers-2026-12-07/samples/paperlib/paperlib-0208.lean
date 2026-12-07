@[expose] public section

open MulOpposite

open scoped Pointwise

namespace Subgroup

section HeapAndPruferBaer

variable {G : Type*} [Group G] {S T s : Set G} {a b g g₁ g₂ x y : G} {H H₁ H₂ : Subgroup G}

@[to_additive (attr := simp, norm_cast)] lemma IsMulTernaryClosed.coe_leftDirectionSubgroup
    (hS : IsMulTernaryClosed S) (ha : a ∈ S) :
    ((hS.leftDirectionSubgroup ha : Subgroup G) : Set G) = op a⁻¹ • S := rfl

end HeapAndPruferBaer
end Subgroup
end
