public section

namespace Papers.arxiv_2602_19259

open Matrix Finset Cslib.Quantum

section CodeConstruction

theorem exists_well_separated_code {n m : ℕ} (hm : 64 * Real.logb 2 (n : ℝ) ≤ (m : ℝ)) :
    ∃ C : Fin n → (Fin m → Bool),
      ∀ i j : Fin n, i ≠ j → (m : ℝ) / 4 ≤ (hammingDist (C i) (C j) : ℝ) := by
  by_cases hn2 : n < 2
  · refine ⟨fun _ _ ↦ false, fun i j hij ↦ ?_⟩
    exact absurd (Fin.ext (by omega)) hij
  have hn : 2 ≤ n := Nat.le_of_not_lt hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hn)
  have hm_pos : 0 < m := by
    have : (64 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
  -- Union bound over all ordered distinct pairs `(i, j)`.
  let Pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
  let Bad (p : Fin n × Fin n) : Finset (Fin n → (Fin m → Bool)) :=
    Finset.univ.filter fun C ↦ (hammingDist (C p.1) (C p.2) : ℝ) < (m : ℝ) / 4
  have hunion_le :
      (#(Pairs.biUnion Bad) : ℝ) ≤
        (Pairs.card : ℝ) * (((2 : ℝ) ^ m) ^ n * Real.exp (-(m : ℝ) / 8)) := by
    calc
      (#(Pairs.biUnion Bad) : ℝ)
        ≤ ∑ p ∈ Pairs, (#(Bad p) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Pairs, (((2 : ℝ) ^ m) ^ n * Real.exp (-(m : ℝ) / 8)) :=
          Finset.sum_le_sum fun p hp ↦ card_bad_pair_tables_le hm_pos (Finset.mem_filter.mp hp).2
      _ = (Pairs.card : ℝ) * (((2 : ℝ) ^ m) ^ n * Real.exp (-(m : ℝ) / 8)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hPairs_le : (Pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hle : Pairs.card ≤ Fintype.card (Fin n × Fin n) := Finset.card_le_univ Pairs
    rw [Fintype.card_prod, Fintype.card_fin, ← sq] at hle
    exact_mod_cast hle
  -- Bound `n² * exp(-m / 8) < 1` from `m ≥ 64 log₂ n`.
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hm_div_8 : 3 * Real.log (n : ℝ) ≤ (m : ℝ) / 8 := by
    have hlogb_gt : Real.log (n : ℝ) < Real.logb 2 (n : ℝ) := by
      rw [Real.logb, lt_div_iff₀ hlog2_pos]
      nlinarith
    linarith
  have hexp_le : Real.exp (-(m : ℝ) / 8) ≤ ((n : ℝ) ^ 3)⁻¹ := by
    calc
      Real.exp (-(m : ℝ) / 8) ≤ Real.exp (-(3 * Real.log (n : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (3 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
      _ = ((n : ℝ) ^ 3)⁻¹ := by
        rw [show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          ← Real.log_pow, Real.exp_log (pow_pos hn_pos 3)]
  have hprob_lt_one : (Pairs.card : ℝ) * Real.exp (-(m : ℝ) / 8) < 1 := by
    calc
      (Pairs.card : ℝ) * Real.exp (-(m : ℝ) / 8)
        ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 3)⁻¹ :=
          mul_le_mul hPairs_le hexp_le (Real.exp_nonneg _) (by positivity)
      _ = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
      _ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
  have hstrict : #(Pairs.biUnion Bad) < Fintype.card (Fin n → (Fin m → Bool)) := by
    have htot : (Fintype.card (Fin n → (Fin m → Bool)) : ℝ) = ((2 : ℝ) ^ m) ^ n := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_bool]
      push_cast
      rfl
    have hlt : (#(Pairs.biUnion Bad) : ℝ) < (Fintype.card (Fin n → (Fin m → Bool)) : ℝ) := by
      rw [htot]
      calc
        (#(Pairs.biUnion Bad) : ℝ)
          ≤ ((Pairs.card : ℝ) * Real.exp (-(m : ℝ) / 8)) * ((2 : ℝ) ^ m) ^ n := by
            linarith [hunion_le]
        _ < 1 * ((2 : ℝ) ^ m) ^ n := mul_lt_mul_of_pos_right hprob_lt_one (by positivity)
        _ = ((2 : ℝ) ^ m) ^ n := one_mul _
    exact_mod_cast hlt
  have hne : (Finset.univ \ Pairs.biUnion Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin n → (Fin m → Bool))) ⊆ Pairs.biUnion Bad :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨C, hC⟩ := hne
  refine ⟨C, fun i j hij ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : C ∈ Pairs.biUnion Bad :=
    Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
  exact (Finset.mem_sdiff.mp hC).2 hmem

end CodeConstruction
end Papers.arxiv_2602_19259
end
