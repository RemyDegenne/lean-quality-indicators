@[expose] public section

namespace SimpleGraph

variable {V : Type*}

section LogLinearSpanner

theorem exists_isMultSpanner_log_linear (G : SimpleGraph V) [Fintype V] :
    ∃ H : SimpleGraph V,
      G.IsMultSpanner (2 * ((Nat.clog 2 (Fintype.card V) + 1 : ℕ) : ℝ) - 1) H ∧
      G.IsMultSpanner (2 * Real.logb 2 (max (Fintype.card V : ℝ) 2) + 3) H ∧
      ∀ [Fintype H.edgeSet], H.edgeFinset.card ≤ 3 * Fintype.card V := by
  let n : ℕ := Fintype.card V
  let k : ℕ := Nat.clog 2 n + 1
  have hk : 1 ≤ k := Nat.le_add_left 1 _
  obtain ⟨H, hspan, _, hedge⟩ := exists_isMultSpanner_card_le G hk
  have hn_le_pow : n ≤ 2 ^ k := by
    calc n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
      _ ≤ 2 ^ (Nat.clog 2 n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hrpow_le_two : (n : ℝ) ^ ((1 : ℝ) / k) ≤ 2 := by
    have hn_real : (n : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
      have h : ((n : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.cast_le.mpr hn_le_pow
      simpa [Real.rpow_natCast] using h
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_real
      (div_nonneg zero_le_one (Nat.cast_nonneg k))
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h2 : ((2 : ℝ) ^ (k : ℝ)) ^ ((1 : ℝ) / k) = 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      have : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := mul_one_div_cancel hk_pos.ne'
      rw [this, Real.rpow_one]
    exact hpow.trans_eq h2
  have hstretch_le : 2 * (k : ℝ) - 1 ≤ 2 * Real.logb 2 (max (n : ℝ) 2) + 3 := by
    by_cases hn2 : n ≤ 1
    · have hclog0 : Nat.clog 2 n = 0 := Nat.clog_of_right_le_one hn2 2
      have hmax : max (n : ℝ) 2 = 2 := by
        apply max_eq_right
        have : (n : ℝ) ≤ 1 := by exact_mod_cast hn2
        linarith
      have hlogb : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
      simp only [k, hclog0, zero_add, Nat.cast_one, hmax, hlogb]
      norm_num
    · have hn_ge2 : 2 ≤ n := by omega
      have hclog_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
      have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n :=
        (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
      have hpow_lt_real : (2 : ℝ) ^ ((Nat.clog 2 n - 1 : ℕ) : ℝ) < (n : ℝ) := by
        have h : ((2 ^ (Nat.clog 2 n - 1) : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hpow_lt
        simpa [Real.rpow_natCast] using h
      have hlog_lt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
        exact hpow_lt_real
      have hclog_cast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
        rw [Nat.cast_sub hclog_pos, Nat.cast_one]
      have hmax : max (n : ℝ) 2 = (n : ℝ) := max_eq_left (by exact_mod_cast hn_ge2)
      rw [hmax]
      simp only [k, Nat.cast_add, Nat.cast_one]
      linarith
  refine ⟨H, hspan, hspan.mono_stretch fun d ↦ ?_, fun [_] ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right hstretch_le (Nat.cast_nonneg d)
  · have hreal : (H.edgeFinset.card : ℝ) ≤ (3 * n : ℕ) := by
      calc (H.edgeFinset.card : ℝ)
          ≤ (n : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / k) + 1) := hedge
        _ ≤ (n : ℝ) * (2 + 1) := by gcongr
        _ = (3 * n : ℕ) := by push_cast; ring
    exact Nat.cast_le.mp hreal

end LogLinearSpanner
end SimpleGraph
end
