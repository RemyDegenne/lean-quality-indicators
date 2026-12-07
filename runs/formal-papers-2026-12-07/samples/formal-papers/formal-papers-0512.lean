@[expose] public section

namespace Papers.arxiv_2202_10205

open Combinatorics

open scoped PowerSeries

export AirPocketDyckPath (inLowerLayer_iff_not_inUpperLayer)

theorem rtlBottomSeries_eq (R : Type*) [Semiring R] (k : ℕ) :
    rtlBottomSeries R k =
      PowerSeries.X * rtlBottomSeries R (k + 1) +
        PowerSeries.X * ∑ j ∈ Finset.range k, rtlTopSeries R j := by
  have hX0 : PowerSeries.constantCoeff (PowerSeries.X : R⟦X⟧) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_X]
  ext n; cases n with
  | zero =>
    rw [coeff_rtlBottomSeries, rtlBottomCount_zero, Nat.cast_zero, map_add,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, map_mul, hX0, zero_mul, zero_mul, add_zero]
  | succ n =>
    rw [coeff_rtlBottomSeries, rtlBottomCount_succ_eq, Nat.cast_add, Nat.cast_sum, map_add,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_rtlBottomSeries, map_sum]
    simp only [coeff_rtlTopSeries]

end Papers.arxiv_2202_10205
end
