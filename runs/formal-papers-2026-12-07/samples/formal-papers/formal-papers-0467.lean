public section

namespace Papers.arxiv_2508_08267

open MeasureTheory Set

open scoped Real EuclideanGeometry

section TheoremHard

theorem row_tiling_remainder_eq_zero {n a b : ℕ} (hb : 1 ≤ b) (hquad : n * b ^ 2 = a ^ 2) :
    a % b = 0 ∧ ∃ k : ℕ, a = k * b := by
  let k := a / b
  let r := a % b
  have hr_lt : r < b := Nat.mod_lt a (by omega)
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (by omega)
  have ha_decomp : a = k * b + r := by
    have hdiv := Nat.div_add_mod a b
    dsimp only [k, r]
    linarith [Nat.mul_comm b (a / b)]
  let lam : ℚ := (r : ℚ) / (b : ℚ)
  have hlam_nonneg : 0 ≤ lam := div_nonneg (Nat.cast_nonneg r) hb_pos.le
  have hlam_lt_one : lam < 1 := (div_lt_one hb_pos).mpr (by exact_mod_cast hr_lt)
  have ha_rat : (a : ℚ) = ((k : ℚ) + lam) * (b : ℚ) := by
    have ha_q : (a : ℚ) = (k : ℚ) * (b : ℚ) + (r : ℚ) := by exact_mod_cast ha_decomp
    dsimp only [lam]
    field_simp [hb_pos.ne']
    linarith
  let q : ℚ := (k : ℚ) + lam
  have hq_sq : (n : ℚ) = q ^ 2 := by
    have hquad_q : (n : ℚ) * (b : ℚ) ^ 2 = (a : ℚ) ^ 2 := by exact_mod_cast hquad
    have hb2_ne : (b : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hb_pos.ne'
    have hmul : (n : ℚ) * (b : ℚ) ^ 2 = q ^ 2 * (b : ℚ) ^ 2 := by
      calc
        (n : ℚ) * (b : ℚ) ^ 2 = (a : ℚ) ^ 2 := hquad_q
        _ = (q * (b : ℚ)) ^ 2 := by rw [ha_rat]
        _ = q ^ 2 * (b : ℚ) ^ 2 := by ring
    exact mul_right_cancel₀ hb2_ne hmul
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  have hq_num : (q.num : ℚ) = q * (q.den : ℚ) := by
    conv_rhs => arg 1; rw [← Rat.num_div_den q]
    exact (div_mul_cancel₀ _ hden_pos.ne').symm
  have hnat_sq : q.num.natAbs ^ 2 = n * q.den ^ 2 := by
    have hz : q.num ^ 2 = (n : ℤ) * (q.den : ℤ) ^ 2 := by
      have hq_real : ((q.num ^ 2 : ℤ) : ℚ) = (((n : ℤ) * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
        push_cast
        rw [hq_num, hq_sq]
        ring
      exact_mod_cast hq_real
    zify
    rw [sq_abs]
    exact hz
  have hden_dvd : q.den ∣ q.num.natAbs :=
    (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨n, by linarith⟩
  have hden_eq_one : q.den = 1 := Nat.Coprime.eq_one_of_dvd q.reduced.symm hden_dvd
  have hlam_int : lam = ((q.num - (k : ℤ) : ℤ) : ℚ) := by
    have hq_eq : q = (q.num : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q]
      rw [hden_eq_one]
      simp
    have hk_lam : lam = q - (k : ℚ) := by dsimp only [q]; ring
    rw [Int.cast_sub, Int.cast_natCast, hk_lam]
    exact congrArg (· - (k : ℚ)) hq_eq
  have hdiff_zero : q.num - (k : ℤ) = 0 := by
    have h0 : (0 : ℤ) ≤ q.num - (k : ℤ) := by
      have : (((0 : ℤ) : ℚ)) ≤ ((q.num - (k : ℤ) : ℤ) : ℚ) := by
        simpa [hlam_int] using hlam_nonneg
      exact_mod_cast this
    have h1 : q.num - (k : ℤ) < 1 := by
      have : ((q.num - (k : ℤ) : ℤ) : ℚ) < ((1 : ℤ) : ℚ) := by
        simpa [hlam_int] using hlam_lt_one
      exact_mod_cast this
    omega
  have hlam_zero : lam = 0 := by rw [hlam_int, hdiff_zero]; simp
  have hr_zero : r = 0 := by
    have hr_q : (r : ℚ) = 0 := by
      have := congrArg (fun t : ℚ ↦ t * (b : ℚ)) hlam_zero
      dsimp only [lam] at this
      rw [div_mul_cancel₀ _ hb_pos.ne', zero_mul] at this
      exact this
    exact_mod_cast hr_q
  refine ⟨hr_zero, k, ?_⟩
  omega

end TheoremHard
end Papers.arxiv_2508_08267
end
