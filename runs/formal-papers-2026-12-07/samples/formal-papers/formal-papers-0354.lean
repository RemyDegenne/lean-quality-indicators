@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set

open scoped Matrix Topology

namespace Papers.arxiv_2412_17257

variable {K Nx Ny Nd : ℕ}

theorem twoPointMechanism_mem_momentAmbiguitySet {Nd : ℕ} {μ σ ς : DemandVec Nd}
    {τ s k : ℝ} (hk : 1 ≤ k) (hs : s ∈ Set.Ico (1 : ℝ) 2)
    (hmu : μ ∈ nonnegDemandSet Nd) (hς : ∀ i, 0 ≤ ς i) (hςσ : ∀ i, ς i ≤ σ i)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) :
    twoPointMechanism μ ς τ s k ∈ momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ) := by
  by_cases h : τ = 0 ∨ ς = 0
  · rw [twoPointMechanism_zero_eq_dirac μ ς τ s k h]
    exact dirac_mem_momentAmbiguitySet _ (smul_mem_nonnegDemandSet hmu (by linarith))
  · rcases not_or.mp h with ⟨hτ_ne, hς_ne⟩
    have hpos : ∃ i : Fin Nd, 0 < ς i := by
      by_contra hno
      push Not at hno
      apply hς_ne
      ext i
      exact le_antisymm (hno i) (hς i)
    obtain ⟨hτ_lt1, _⟩ := sqrt_div_mul_le_of_le_tauMax hmu hς hpos hτ1
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ_ne)
    have h1mτ_pos : 0 < 1 - τ := sub_pos.mpr hτ_lt1
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ0, hτ_lt1.le⟩
    let t : unitInterval := ⟨τ, hτ_mem.1, hτ_mem.2⟩
    let d_h := twoPointHighLoc μ ς τ s k
    let d_l := twoPointLowLoc μ ς τ s k
    have hd_h : d_h = k • μ + (Real.sqrt ((1 - τ) / τ) * k ^ (s / 2)) • ς := by
      dsimp only [d_h, twoPointHighLoc_def]
      split_ifs; rfl
    have hd_l : d_l = k • μ - (Real.sqrt (τ / (1 - τ)) * k ^ (s / 2)) • ς := by
      dsimp only [d_l, twoPointLowLoc_def]
      split_ifs; rfl
    have hbal : τ * Real.sqrt ((1 - τ) / τ) = (1 - τ) * Real.sqrt (τ / (1 - τ)) := by
      have h1 : τ * Real.sqrt ((1 - τ) / τ) = Real.sqrt (τ * (1 - τ)) := by
        calc
          τ * Real.sqrt ((1 - τ) / τ) = Real.sqrt (τ ^ 2) * Real.sqrt ((1 - τ) / τ) := by
              rw [Real.sqrt_sq hτ0]
          _ = Real.sqrt (τ ^ 2 * ((1 - τ) / τ)) := (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt (τ * (1 - τ)) := by congr 1; field_simp
      have h2 : (1 - τ) * Real.sqrt (τ / (1 - τ)) = Real.sqrt (τ * (1 - τ)) := by
        calc
          (1 - τ) * Real.sqrt (τ / (1 - τ)) =
              Real.sqrt ((1 - τ) ^ 2) * Real.sqrt (τ / (1 - τ)) := by
              rw [Real.sqrt_sq h1mτ_pos.le]
          _ = Real.sqrt ((1 - τ) ^ 2 * (τ / (1 - τ))) := (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt (τ * (1 - τ)) := by congr 1; field_simp
      exact h1.trans h2.symm
    have hmean : ∫ d, d ∂(ProbabilityTheory.bernoulliMeasure d_h d_l t) = k • μ := by
      rw [integral_bernoulliMeasure]
      ext i
      simp only [t, hd_h, hd_l, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      calc
        τ * (k * μ i + Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * ς i) +
            (1 - τ) * (k * μ i - Real.sqrt (τ / (1 - τ)) * k ^ (s / 2) * ς i)
            = k * μ i + (τ * Real.sqrt ((1 - τ) / τ) - (1 - τ) * Real.sqrt (τ / (1 - τ))) *
                (k ^ (s / 2) * ς i) := by ring
        _ = k * μ i := by rw [hbal, sub_self, zero_mul, add_zero]
    rw [mem_momentAmbiguitySet_iff, twoPointMechanism_eq_bernoulli _ _ _ _ hτ_mem hτ_ne hς_ne]
    refine ⟨isFiniteSecondMomentProb_bernoulliMeasure _ _ _, ?_, hmean, fun i ↦ ?_⟩
    · refine bernoulliMeasure_apply_of_notMem_of_notMem t
        (measurableSet_nonnegDemandSet Nd).compl ?_ ?_
      · exact not_not.mpr (twoPointHighLoc_mem_nonnegDemandSet (by linarith) hmu hς)
      · exact not_not.mpr (twoPointLowLoc_mem_nonnegDemandSet hk hs hmu hς hτ1)
    · rw [integral_bernoulliMeasure _ _ _ (fun d : DemandVec Nd ↦ (d i - (k • μ) i) ^ 2)]
      change (t : ℝ) * (d_h i - (k • μ) i) ^ 2 +
          (1 - (t : ℝ)) * (d_l i - (k • μ) i) ^ 2 ≤ ((k ^ (s / 2)) • σ) i ^ 2
      rw [hd_h, hd_l]
      simp only [t, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        add_sub_cancel_left, sub_sub_cancel_left]
      have hsq1 : (Real.sqrt ((1 - τ) / τ)) ^ 2 = (1 - τ) / τ :=
        Real.sq_sqrt (div_nonneg h1mτ_pos.le hτ_pos.le)
      have hsq2 : (Real.sqrt (τ / (1 - τ))) ^ 2 = τ / (1 - τ) :=
        Real.sq_sqrt (div_nonneg hτ_pos.le h1mτ_pos.le)
      have hvar_eq :
          τ * (Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * ς i) ^ 2 +
              (1 - τ) * (-(Real.sqrt (τ / (1 - τ)) * k ^ (s / 2) * ς i)) ^ 2 =
            (k ^ (s / 2) * ς i) ^ 2 := by
        calc
          τ * (Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * ς i) ^ 2 +
              (1 - τ) * (-(Real.sqrt (τ / (1 - τ)) * k ^ (s / 2) * ς i)) ^ 2
              = (τ * (Real.sqrt ((1 - τ) / τ)) ^ 2 + (1 - τ) * (Real.sqrt (τ / (1 - τ))) ^ 2) *
                  (k ^ (s / 2) * ς i) ^ 2 := by ring
          _ = (τ * ((1 - τ) / τ) + (1 - τ) * (τ / (1 - τ))) * (k ^ (s / 2) * ς i) ^ 2 := by
              rw [hsq1, hsq2]
          _ = (k ^ (s / 2) * ς i) ^ 2 := by
              rw [mul_div_cancel₀ _ hτ_pos.ne', mul_div_cancel₀ _ h1mτ_pos.ne']
              ring
      rw [hvar_eq]
      have hk_nonneg : 0 ≤ k ^ (s / 2) := Real.rpow_nonneg (by linarith) _
      exact pow_le_pow_left₀ (mul_nonneg hk_nonneg (hς i))
        (mul_le_mul_of_nonneg_left (hςσ i) hk_nonneg) 2

end Papers.arxiv_2412_17257
end
