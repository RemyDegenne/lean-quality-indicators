public section

namespace PaperLib

open scoped ArithmeticFunction.Moebius

namespace Int

theorem abs_cohenRamanujanSum_le_natAbs_mul_sigma_zero (s r : ℕ) {n : ℤ} (hn : n ≠ 0) :
    |cohenRamanujanSum s r n| ≤ (n.natAbs : ℤ) * ArithmeticFunction.sigma 0 r := by
  refine abs_cohenRamanujanSum_le_of_dvd_bound (Nat.cast_nonneg _) fun d _ hdn ↦ ?_
  exact Int.ofNat_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hdn))

end Int
end PaperLib
end
