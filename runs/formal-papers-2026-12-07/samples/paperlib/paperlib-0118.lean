public section

noncomputable section

open Finset

open scoped Nat PowerSeries

namespace Polynomial

section GeneratingSeries

section Formal

variable (K : Type*) [Field K] [CharZero K]

@[simp]
theorem genLaguerreNegBinomSeries_zero :
    genLaguerreNegBinomSeries K 0 = PowerSeries.mk fun _ ↦ (1 : K) := by
  ext m
  rw [coeff_genLaguerreNegBinomSeries, PowerSeries.coeff_mk, zero_add, Ring.choose_natCast,
    Nat.choose_self, Nat.cast_one]

end Formal
end GeneratingSeries
end Polynomial
end
end
