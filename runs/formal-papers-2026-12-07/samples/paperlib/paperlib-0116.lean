public section

noncomputable section

open Function Set

open scoped Pointwise Polynomial

namespace PaperLib

namespace LeviCivita

section MagnitudeAndValuationSubring

theorem constPart_mul_of_isAtMostFinite {R : Type*} [Semiring R] {a b : LeviCivita R}
    (ha : IsAtMostFinite a) (hb : IsAtMostFinite b) :
    constPart (a * b) = constPart a * constPart b := by
  change (toHahnSeries (a * b)).coeff 0 = (toHahnSeries a).coeff 0 * (toHahnSeries b).coeff 0
  rw [RingHom.map_mul]; exact HahnSeries.coeff_zero_mul_of_nonneg ha hb

end MagnitudeAndValuationSubring
end LeviCivita
end PaperLib
end
end
