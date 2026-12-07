@[expose] public section

open IsLocalRing

open scoped Polynomial PowerSeries

namespace EtaleCohomology.TowerDescent

section ConcreteRealizations

theorem counterexample_central_twist_zero_series (p : ℕ) [Fact p.Prime] {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) (n : ℕ) :
    PowerSeries.constantCoeff (padicTwistSeriesEquiv hu 0 (Iwasawa.omegaSeries p ℤ_[p] n)) = 0 := by
  rw [padicTwistSeriesEquiv_zero, RingEquiv.refl_apply, Iwasawa.constantCoeff_omegaSeries]

end ConcreteRealizations
end EtaleCohomology.TowerDescent
end
