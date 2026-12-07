public section

noncomputable section

open Complex Filter MeasureTheory Set

open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2608_08683

section LocalizedAmplitude

theorem exists_norm_iteratedDeriv_dyadicAmp_t_le {a : ℝ × ℝ × ℝ → ℂ} (ha : ContDiff ℝ 2 a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ℓ m n : ℤ}, ℓ ≤ 1 → m ≤ 1 → n ≤ 1 →
        ∀ (x y t : ℝ), ∀ N ∈ ({0, 1, 2} : Finset ℕ),
          ‖iteratedDeriv N (fun s ↦ dyadicAmp a ℓ m n (x, y, s)) t‖ ≤
            C * ((2 : ℝ) ^ n)⁻¹ ^ N := by
  obtain ⟨M, hM0, hMa⟩ := exists_norm_iteratedDeriv_t_le_on_cube4 ha
  obtain ⟨B₀, hB₀0, hB₀⟩ := exists_norm_iteratedDeriv_dyadicPhi_le 0
  obtain ⟨B₁, _, hB₁⟩ := exists_norm_iteratedDeriv_dyadicPhi_le 1
  obtain ⟨B₂, _, hB₂⟩ := exists_norm_iteratedDeriv_dyadicPhi_le 2
  set C := 16 * M * max B₀ (max B₁ B₂)
  have hC0 : 0 ≤ C := by
    have : 0 ≤ max B₀ (max B₁ B₂) := hB₀0.trans (le_max_left _ _)
    positivity
  refine ⟨C, hC0, fun {ℓ m n} hℓ hm hn x y t N hN ↦ ?_⟩
  have hN2 : N ≤ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hN
    omega
  have hrhs_nn : 0 ≤ C * ((2 : ℝ) ^ n)⁻¹ ^ N := by positivity
  have hzero_deriv : iteratedDeriv N (fun _ : ℝ ↦ (0 : ℂ)) t = 0 := by
    interval_cases N <;> simp
  by_cases hx4 : |x| ≤ 4
  · by_cases hy4 : |y| ≤ 4
    · by_cases ht4 : |t| ≤ 4
      · have heq : (fun s ↦ dyadicAmp a ℓ m n (x, y, s)) =
            fun s ↦ ((dyadicPhi ℓ x : ℂ) * (dyadicPhi m y : ℂ)) *
              (a (x, y, s) * (dyadicPhi n s : ℂ)) := by
          ext s
          rw [dyadicAmp_def]
          ring
        have hc : ‖(dyadicPhi ℓ x : ℂ) * (dyadicPhi m y : ℂ)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          nlinarith [abs_dyadicPhi_le_one ℓ x, abs_dyadicPhi_le_one m y,
            abs_nonneg (dyadicPhi ℓ x), abs_nonneg (dyadicPhi m y)]
        rw [heq]
        exact norm_iteratedDeriv_mul_cutoff_le ha hM0 hB₀0 hx4 hy4 ht4 hMa hc
          (contDiff_dyadicPhi n) hn (hB₀ n t) (hB₁ n t) (hB₂ n t) hN2
      · have ht4' : 4 < |t| := lt_of_not_ge ht4
        have hopen : IsOpen {s : ℝ | (2 : ℝ) ^ (n + 1) < |s|} :=
          isOpen_lt continuous_const continuous_abs
        have ht_mem : t ∈ {s : ℝ | (2 : ℝ) ^ (n + 1) < |s|} := by
          have hle : (2 : ℝ) ^ (n + 1) ≤ 4 := by
            calc (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
                  zpow_le_zpow_right₀ (by norm_num) (by omega)
              _ = 4 := by norm_num
          exact hle.trans_lt ht4'
        have hev : (fun s ↦ dyadicAmp a ℓ m n (x, y, s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) := by
          filter_upwards [hopen.mem_nhds ht_mem] with s hs
          rw [dyadicAmp_def, dyadicPhi_eq_zero_of_le_abs (le_of_lt hs)]
          simp
        rw [hev.iteratedDeriv_eq N, hzero_deriv, norm_zero]
        exact hrhs_nn
    · have hy4' : 4 < |y| := lt_of_not_ge hy4
      have hy0 : dyadicPhi m y = 0 := by
        apply dyadicPhi_eq_zero_of_le_abs
        have hle : (2 : ℝ) ^ (m + 1) ≤ 4 := by
          calc (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = 4 := by norm_num
        exact hle.trans hy4'.le
      have heq : (fun s ↦ dyadicAmp a ℓ m n (x, y, s)) = fun _ ↦ (0 : ℂ) := by
        ext s; simp [dyadicAmp_def, hy0]
      rw [heq, hzero_deriv, norm_zero]
      exact hrhs_nn
  · have hx4' : 4 < |x| := lt_of_not_ge hx4
    have hx0 : dyadicPhi ℓ x = 0 := by
      apply dyadicPhi_eq_zero_of_le_abs
      have hle : (2 : ℝ) ^ (ℓ + 1) ≤ 4 := by
        calc (2 : ℝ) ^ (ℓ + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = 4 := by norm_num
      exact hle.trans hx4'.le
    have heq : (fun s ↦ dyadicAmp a ℓ m n (x, y, s)) = fun _ ↦ (0 : ℂ) := by
      ext s; simp [dyadicAmp_def, hx0]
    rw [heq, hzero_deriv, norm_zero]
    exact hrhs_nn

end LocalizedAmplitude
end Papers.arxiv_2608_08683
end
end
