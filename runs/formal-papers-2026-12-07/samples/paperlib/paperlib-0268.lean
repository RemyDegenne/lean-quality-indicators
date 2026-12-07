@[expose] public section

namespace NumberTheory.Iwasawa.KatoSyntomic.CuspDivisorLattice

section ConcreteProducersAndSharpness

theorem card_primCuspFiber_two_three (w : PrimCuspVec 2) : (primCuspFiber 2 3 w).card = 8 :=
  @card_primCuspFiber_of_prime_not_dvd 2 3 _ ⟨by decide⟩ (by decide) w

end ConcreteProducersAndSharpness
end NumberTheory.Iwasawa.KatoSyntomic.CuspDivisorLattice
end
