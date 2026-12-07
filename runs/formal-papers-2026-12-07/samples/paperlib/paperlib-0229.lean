public section

universe u v

namespace PaperLib

section JohnsonsTheoremPoly

theorem LinearMap.map_one_eq_one_of_mul_eq_smul {R : Type u} {E : Type v}
    [Ring R] [Ring E] [Module R E] (i : R →ₗ[R] E)
    (hsmul : ∀ (r : R) (y : E), i r * y = r • y) : i 1 = 1 :=
  (mul_one (i 1)).symm.trans ((hsmul 1 1).trans (one_smul R 1))

end JohnsonsTheoremPoly
end PaperLib
end
