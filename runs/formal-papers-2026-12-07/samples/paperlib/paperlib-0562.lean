public section

namespace PaperLib

namespace IsPrimeRing

section PrimeCenter

variable {R : Type*} [NonUnitalRing R] [IsPrimeRing R]

theorem eq_zero_or_eq_zero_of_mem_center_mul_eq_zero {c a : R} (hc : c ∈ Set.center R)
    (hca : c * a = 0) : c = 0 ∨ a = 0 :=
  (eq_zero_or_eq_zero_of_mul_mem_center_eq_zero hc
    ((Semigroup.mem_center_iff.mp hc a).trans hca)).symm

end PrimeCenter
end IsPrimeRing
end PaperLib
end
