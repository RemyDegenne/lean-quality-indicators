@[expose] public section

namespace NumberTheory.ArithmeticFunction.HudsonCharacterProfiles

section ModFourAndDyadic

theorem hudsonModFour_def {R : Type*} [CommRing R] (ε : R) (n : ℕ) :
    hudsonModFour ε n = if n = 0 then 0 else
      ∏ p ∈ n.primeFactors,
        (if p = 2 then ε else (ZMod.χ₄ (p : ZMod 4) : R)) ^ n.factorization p := rfl

end ModFourAndDyadic
end NumberTheory.ArithmeticFunction.HudsonCharacterProfiles
end
