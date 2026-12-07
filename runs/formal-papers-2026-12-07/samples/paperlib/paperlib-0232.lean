public section

namespace AlgebraicGeometry

namespace WeightedCoordAlg

universe u

noncomputable section ArtinZhangSerreQuotient

open CategoryTheory Limits

variable {k : Type u} [CommRing k] {n : ℕ}

@[grind =] theorem coarsenedLineObjZeroIso_inv_apply (p : Fin (n + 2) → ℕ)
    (lam : Fin n → k) (x : WeightedCoordAlg p lam) :
    (coarsenedLineObjZeroIso p lam).inv.hom x = x := by rfl

end ArtinZhangSerreQuotient
end WeightedCoordAlg
end AlgebraicGeometry
end
