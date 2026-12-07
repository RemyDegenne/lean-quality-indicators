@[expose] public section

section ZaksCarlitzDedekind

open Algebra Ideal UniqueFactorizationMonoid

open scoped nonZeroDivisors

namespace IsDedekindDomain

variable {R : Type*} [CommRing R]

variable [IsDedekindDomain R]

@[simp, grind =] lemma spanWeight_one : spanWeight (1 : R) = 0 := by
  rw [spanWeight_def, Ideal.span_singleton_one, ← Ideal.one_eq_top, normalizedFactors_one,
    Multiset.map_zero, Multiset.sum_zero]

end IsDedekindDomain
end ZaksCarlitzDedekind
end
