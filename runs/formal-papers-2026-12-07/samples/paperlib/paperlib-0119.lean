@[expose] public section

namespace BrauerConfiguration

open TauCeti TauCeti.PathAlgebra TauCeti.Quiver

section ExplicitBases

@[grind =] lemma orbitChainIndexEquiv_apply_val {H : Type*} [Finite H]
    (Γ : BrauerConfiguration H) (h : H) (j : ℕ) (r : Γ.OrbitChainIndex h j) :
    (Γ.orbitChainIndexEquiv h j r : ℕ) =
      r.1 - (Γ.specialCycleLength h + 1 - min j (Γ.specialCycleLength h)) := rfl

end ExplicitBases
end BrauerConfiguration
end
