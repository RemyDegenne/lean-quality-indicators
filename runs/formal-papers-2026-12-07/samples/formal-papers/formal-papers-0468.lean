public section

namespace Papers.arxiv_1710_10875

open ArithmeticFunction Finset

section Extensions

theorem ratExtSumPrimeFactorsDiv_div_of_coprime (a x : ℤ) {y : ℕ} (hy : 0 < y)
    (hxy : x.natAbs.Coprime y) :
    ratExtSumPrimeFactorsDiv a ((x : ℚ) / (y : ℚ)) =
      (intExtSumPrimeFactorsOdd a x : ℚ) / (intExtSumPrimeFactorsOdd a y : ℚ) := by
  have hyZ : (0 : ℤ) < (y : ℤ) := Int.natCast_pos.mpr hy
  have hcop : Nat.Coprime x.natAbs (y : ℤ).natAbs := by simpa using hxy
  have hnum : ((x : ℚ) / ((y : ℤ) : ℚ)).num = x := Rat.num_div_eq_of_coprime hyZ hcop
  have hden : ((x : ℚ) / ((y : ℤ) : ℚ)).den = y :=
    by exact_mod_cast Rat.den_div_eq_of_coprime hyZ hcop
  rw [ratExtSumPrimeFactorsDiv_def, show (y : ℚ) = ((y : ℤ) : ℚ) by simp, hnum, hden]

end Extensions
end Papers.arxiv_1710_10875
end
