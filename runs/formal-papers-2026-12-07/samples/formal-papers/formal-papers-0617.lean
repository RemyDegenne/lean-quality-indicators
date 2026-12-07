@[expose] public section

namespace Papers.arxiv_2402_01429

namespace Combinatorics

open PowerSeries

section WeightedTrinomialsAndCoefficients

theorem skewStanleyPrefixCount_values :
    skewStanleyPrefixCount 0 = 1 ∧ skewStanleyPrefixCount 1 = 1 ∧
      skewStanleyPrefixCount 2 = 2 ∧ skewStanleyPrefixCount 3 = 3 ∧
      skewStanleyPrefixCount 4 = 5 ∧ skewStanleyPrefixCount 5 = 10 ∧
      skewStanleyPrefixCount 6 = 20 ∧ skewStanleyPrefixCount 7 = 38 ∧
      skewStanleyPrefixCount 8 = 75 ∧ skewStanleyPrefixCount 9 = 150 := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let L : ℚ⟦X⟧ := (1 + z ^ 2) * (1 - 2 * z - z ^ 2)
  let A : ℚ⟦X⟧ := 2 * z ^ 4 + 7 * z ^ 3 + 4 * z ^ 2 - z + 1
  let B : ℚ⟦X⟧ := (2 * z ^ 2 + 5 * z + 2) * z * skewR2
  have hL_eq : L = 1 - 2 * z - 2 * z ^ 3 - z ^ 4 := by dsimp [L]; ring
  have hB_eq : B = (2 * z + 5 * z ^ 2 + 2 * z ^ 3) * skewR2 := by dsimp [B]; ring
  have hmain := one_add_sq_mul_skewPrefixGF_mul
  change L * skewPrefixGF = A - B at hmain
  have hP0 : (skewStanleyPrefixCount 0 : ℚ) = 1 := by
    have hc := congrArg (coeff 0) hmain
    rw [hL_eq, hB_eq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    simp only [Finset.sum_range_one, Nat.sub_zero] at hc
    simpa [A, z] using hc
  have h_coeff : ∀ k : ℕ,
      (skewStanleyPrefixCount (k + 1) : ℚ) =
        2 * (skewStanleyPrefixCount k : ℚ) +
          (if 3 ≤ k + 1 then 2 * (skewStanleyPrefixCount (k + 1 - 3) : ℚ) else 0) +
          (if 4 ≤ k + 1 then (skewStanleyPrefixCount (k + 1 - 4) : ℚ) else 0) +
          (coeff (k + 1) A - coeff (k + 1) B) := fun k ↦ by
    have hc := congrArg (coeff (k + 1)) hmain
    have hL_split : L * skewPrefixGF =
        skewPrefixGF - 2 * z * skewPrefixGF - 2 * z ^ 3 * skewPrefixGF -
          z ^ 4 * skewPrefixGF := by
      rw [hL_eq]; ring
    rw [hL_split, map_sub, map_sub, map_sub, mul_assoc 2 z, coeff_ofNat_mul,
      show 2 * z ^ 3 * skewPrefixGF = 2 * (z ^ 3 * skewPrefixGF) by ring, coeff_ofNat_mul,
      coeff_succ_X_mul, coeff_X_pow_mul', coeff_X_pow_mul', coeff_skewPrefixGF,
      coeff_skewPrefixGF, coeff_skewPrefixGF, coeff_skewPrefixGF, map_sub] at hc
    by_cases h3 : 3 ≤ k + 1 <;> simp only [h3, ↓reduceIte] at hc ⊢ <;>
      (by_cases h4 : 4 ≤ k + 1 <;> simp only [h4, ↓reduceIte] at hc ⊢) <;>
      linear_combination hc
  have hA1 : coeff 1 A = -1 := by
    dsimp [A, z]; simp [coeff_X_pow, coeff_X, coeff_one]
  have hA2 : coeff 2 A = 4 := by
    dsimp [A, z]; simp [coeff_X_pow, coeff_X, coeff_one]
  have hA3 : coeff 3 A = 7 := by
    dsimp [A, z]; simp [coeff_X_pow, coeff_X, coeff_one]
  have hA4 : coeff 4 A = 2 := by
    dsimp [A, z]; simp [coeff_X_pow, coeff_X, coeff_one]
  have hA_ge5 : ∀ n : ℕ, 5 ≤ n → coeff n A = 0 := fun n hn ↦ by
    dsimp [A, z]
    simp [coeff_X_pow, coeff_X, coeff_one, show n ≠ 0 by omega, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega]
  have hB1 : coeff 1 B = 2 * coeff 0 skewR2 := by
    rw [hB_eq, add_mul, add_mul, map_add, map_add, mul_assoc 2 z, coeff_ofNat_mul,
      mul_assoc 5 (z ^ 2), coeff_ofNat_mul, mul_assoc 2 (z ^ 3), coeff_ofNat_mul,
      show z * skewR2 = PowerSeries.X ^ 1 * skewR2 by rw [pow_one],
      coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
    simp
  have hB2 : coeff 2 B = 2 * coeff 1 skewR2 + 5 * coeff 0 skewR2 := by
    rw [hB_eq, add_mul, add_mul, map_add, map_add, mul_assoc 2 z, coeff_ofNat_mul,
      mul_assoc 5 (z ^ 2), coeff_ofNat_mul, mul_assoc 2 (z ^ 3), coeff_ofNat_mul,
      show z * skewR2 = PowerSeries.X ^ 1 * skewR2 by rw [pow_one],
      coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
    simp
  have hB_ge3 : ∀ n : ℕ, 3 ≤ n → coeff n B =
      2 * coeff (n - 1) skewR2 + 5 * coeff (n - 2) skewR2 + 2 * coeff (n - 3) skewR2 :=
    fun n hn ↦ by
      rw [hB_eq, add_mul, add_mul, map_add, map_add, mul_assoc 2 z, coeff_ofNat_mul,
        mul_assoc 5 (z ^ 2), coeff_ofNat_mul, mul_assoc 2 (z ^ 3), coeff_ofNat_mul,
        show z * skewR2 = PowerSeries.X ^ 1 * skewR2 by rw [pow_one],
        coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
      simp [show 1 ≤ n by omega, show 2 ≤ n by omega, hn]
  obtain ⟨r1, r3, r5, r7, _⟩ := coeff_skewR2_odd_values
  have r0 : coeff 0 skewR2 = 0 := coeff_two_mul_skewR2 0
  have r2 : coeff 2 skewR2 = 0 := coeff_two_mul_skewR2 1
  have r4 : coeff 4 skewR2 = 0 := coeff_two_mul_skewR2 2
  have r6 : coeff 6 skewR2 = 0 := coeff_two_mul_skewR2 3
  have r8 : coeff 8 skewR2 = 0 := coeff_two_mul_skewR2 4
  have hP1 : (skewStanleyPrefixCount 1 : ℚ) = 1 := by
    have h := h_coeff 0
    simp only [Nat.not_le_of_gt (by omega : 0 + 1 < 3),
      Nat.not_le_of_gt (by omega : 0 + 1 < 4), ↓reduceIte, add_zero] at h
    rw [hA1, hB1, r0, hP0] at h; linarith
  have hP2 : (skewStanleyPrefixCount 2 : ℚ) = 2 := by
    have h := h_coeff 1
    simp only [Nat.not_le_of_gt (by omega : 1 + 1 < 3),
      Nat.not_le_of_gt (by omega : 1 + 1 < 4), ↓reduceIte, add_zero] at h
    rw [hA2, hB2, r1, r0, hP1] at h; linarith
  have hP3 : (skewStanleyPrefixCount 3 : ℚ) = 3 := by
    have h := h_coeff 2
    simp only [show (3 : ℕ) ≤ 2 + 1 by omega,
      Nat.not_le_of_gt (by omega : 2 + 1 < 4), ↓reduceIte, add_zero] at h
    rw [hA3, hB_ge3 3 (by omega), r2, r1, r0, hP2, hP0] at h; linarith
  have hP4 : (skewStanleyPrefixCount 4 : ℚ) = 5 := by
    have h := h_coeff 3
    simp only [show (3 : ℕ) ≤ 3 + 1 by omega, show (4 : ℕ) ≤ 3 + 1 by omega, ↓reduceIte] at h
    rw [hA4, hB_ge3 4 (by omega), r3, r2, r1, hP3, hP1, hP0] at h; linarith
  have hP5 : (skewStanleyPrefixCount 5 : ℚ) = 10 := by
    have h := h_coeff 4
    simp only [show (3 : ℕ) ≤ 4 + 1 by omega, show (4 : ℕ) ≤ 4 + 1 by omega, ↓reduceIte] at h
    rw [hA_ge5 5 (by omega), hB_ge3 5 (by omega), r4, r3, r2, hP4, hP2, hP1] at h; linarith
  have hP6 : (skewStanleyPrefixCount 6 : ℚ) = 20 := by
    have h := h_coeff 5
    simp only [show (3 : ℕ) ≤ 5 + 1 by omega, show (4 : ℕ) ≤ 5 + 1 by omega, ↓reduceIte] at h
    rw [hA_ge5 6 (by omega), hB_ge3 6 (by omega), r5, r4, r3, hP5, hP3, hP2] at h; linarith
  have hP7 : (skewStanleyPrefixCount 7 : ℚ) = 38 := by
    have h := h_coeff 6
    simp only [show (3 : ℕ) ≤ 6 + 1 by omega, show (4 : ℕ) ≤ 6 + 1 by omega, ↓reduceIte] at h
    rw [hA_ge5 7 (by omega), hB_ge3 7 (by omega), r6, r5, r4, hP6, hP4, hP3] at h; linarith
  have hP8 : (skewStanleyPrefixCount 8 : ℚ) = 75 := by
    have h := h_coeff 7
    simp only [show (3 : ℕ) ≤ 7 + 1 by omega, show (4 : ℕ) ≤ 7 + 1 by omega, ↓reduceIte] at h
    rw [hA_ge5 8 (by omega), hB_ge3 8 (by omega), r7, r6, r5, hP7, hP5, hP4] at h; linarith
  have hP9 : (skewStanleyPrefixCount 9 : ℚ) = 150 := by
    have h := h_coeff 8
    simp only [show (3 : ℕ) ≤ 8 + 1 by omega, show (4 : ℕ) ≤ 8 + 1 by omega, ↓reduceIte] at h
    rw [hA_ge5 9 (by omega), hB_ge3 9 (by omega), r8, r7, r6, hP8, hP6, hP5] at h; linarith
  exact ⟨by exact_mod_cast hP0, by exact_mod_cast hP1, by exact_mod_cast hP2,
    by exact_mod_cast hP3, by exact_mod_cast hP4, by exact_mod_cast hP5,
    by exact_mod_cast hP6, by exact_mod_cast hP7, by exact_mod_cast hP8,
    by exact_mod_cast hP9⟩

end WeightedTrinomialsAndCoefficients
end Combinatorics
end Papers.arxiv_2402_01429
end
