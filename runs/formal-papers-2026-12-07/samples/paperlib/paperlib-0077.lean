public section

open scoped ArithmeticFunction.Moebius

namespace IsPrimitiveRoot

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R] {m : ℕ} {ζ : R}

theorem sum_coprime_pow_eq_moebius_of_coprime (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m)
    {k : ℕ} (hk : k.Coprime m) :
    ∑ r ∈ (Finset.range m).filter (·.Coprime m), ζ ^ (k * r) = μ m := by
  rw [sum_coprime_pow_eq_sum_divisors_moebius hm hζ k, hk.gcd_eq_one, Nat.divisors_one,
    Finset.sum_singleton, Nat.cast_one, one_mul, Nat.div_one]

end IsDomain
end IsPrimitiveRoot
end
