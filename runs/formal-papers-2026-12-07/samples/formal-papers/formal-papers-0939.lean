@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TauCeti.Contour Quadrature

open scoped BigOperators ComplexOrder Interval Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2507_14971

theorem trapezoidal_rule_unitCircle_exact_zpow {n : ℕ} (hn : 1 ≤ n) {m : ℤ}
    (hm_lo : -(n : ℤ) ≤ m) (hm_hi : m ≤ (n : ℤ) - 2) :
    quadratureSum (fun z : ℂ ↦ z ^ m) (rootsOfUnityNode n) (trapezoidalCircleWeight n) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ z in C(0, (1 : ℝ)), z ^ m := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ k : Fin n,
      trapezoidalCircleWeight n k * (rootsOfUnityNode n k) ^ m =
        (n : ℂ)⁻¹ *
          (Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) / (n : ℂ))) ^ (k : ℕ) := by
    intro k
    dsimp [trapezoidalCircleWeight, rootsOfUnityNode]
    rw [div_eq_mul_inv, mul_comm _ (n : ℂ)⁻¹, mul_assoc, ← zpow_one_add₀ (Complex.exp_ne_zero _),
      ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    field_simp [hn_ne]; ring
  rw [quadratureSum_def]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  by_cases hm1 : m = -1
  · subst hm1
    have hsum_one : ∑ k : Fin n,
        (Complex.exp (2 * Real.pi * Complex.I * (((-1 : ℤ) + 1 : ℤ) : ℂ) / (n : ℂ))) ^ (k : ℕ) =
          (n : ℂ) := by
      simp
    have hint_inv : (∮ z in C(0, (1 : ℝ)), z ^ (-1 : ℤ)) = 2 * Real.pi * Complex.I := by
      simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) one_ne_zero
    rw [hsum_one, inv_mul_cancel₀ hn_ne, hint_inv, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]
  · set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) / (n : ℂ))
    have hω_pow : ω ^ n = 1 := by
      dsimp [ω]
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) / (n : ℂ)) =
          ((m + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hn_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (m + 1)
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hq_eq : ((m + 1 : ℤ) : ℂ) = (q : ℂ) * (n : ℂ) := by
        have hmul := congrArg (fun z : ℂ ↦ z * (n : ℂ) / (2 * Real.pi * Complex.I)) hq
        field_simp [hn_ne, Complex.two_pi_I_ne_zero] at hmul ⊢
        linear_combination hmul
      have hq_int : m + 1 = q * (n : ℤ) := by exact_mod_cast hq_eq
      have hq_zero : q = 0 := by
        by_contra hq0
        rcases lt_or_gt_of_ne hq0 with hneg | hpos
        · have hqm1 : q ≤ -1 := by omega
          have hqn : q * (n : ℤ) ≤ -(n : ℤ) := by
            simpa using mul_le_mul_of_nonneg_right hqm1 (Nat.cast_nonneg n)
          have h1 : -(n : ℤ) + 1 ≤ m + 1 := by linarith only [hm_lo]
          have h2 : m + 1 ≤ -(n : ℤ) := hq_int.trans_le hqn
          linarith only [h1, h2]
        · have hq1 : (1 : ℤ) ≤ q := by omega
          have hqn : (n : ℤ) ≤ q * (n : ℤ) := by
            simpa using mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg n)
          have h1 : m + 1 ≤ (n : ℤ) - 1 := by linarith only [hm_hi]
          have h2 : (n : ℤ) ≤ m + 1 := hqn.trans_eq hq_int.symm
          linarith only [h1, h2]
      rw [hq_zero, zero_mul] at hq_int
      omega
    have hgeom : (∑ k : Fin n, ω ^ (k : ℕ)) * (ω - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range, geom_sum_mul, hω_pow, sub_self]
    have hsum_zero : ∑ k : Fin n, ω ^ (k : ℕ) = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)
    have hint_zero : (∮ z in C(0, (1 : ℝ)), z ^ m) = 0 := by
      simpa using circleIntegral.integral_sub_zpow_of_ne (n := m) hm1 (0 : ℂ) (0 : ℂ) 1
    rw [hsum_zero, mul_zero, hint_zero, mul_zero]

end Papers.arxiv_2507_14971
end
end
