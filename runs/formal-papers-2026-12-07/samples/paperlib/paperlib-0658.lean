public section

open scoped nonZeroDivisors Polynomial PowerSeries HahnSeries

namespace ValuationRing

section RankOne

variable {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]

theorem isCompletelyIntegrallyClosed_tfae :
    List.TFAE
      [IsCompletelyIntegrallyClosed V,
        ∀ a b : V, ¬ IsUnit a → b ≠ 0 → ∃ n : ℕ, b ∣ a ^ n,
        Ring.KrullDimLE 1 V] := by
  tfae_have 1 ↔ 2 := isCompletelyIntegrallyClosed_iff_forall_exists_dvd_pow
  tfae_have 3 ↔ 2 := krullDimLE_one_iff_forall_exists_dvd_pow
  tfae_finish

end RankOne
end ValuationRing
end
