public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology

open TauCeti TauCeti.Finance TauCeti.Probability

open scoped ENNReal NNReal

namespace ProbabilityTheory

section Witnesses

theorem exists_continuousMartingale_div_id_not_tendsto_zero :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ Martingale M ℱ P ∧ (∀ ω, Continuous (fun t ↦ M t ω)) ∧
      M 0 = 0 ∧ (∀ t : ℝ≥0, MemLp (M t) 2 P) ∧
      ¬ ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ M t ω / (t : ℝ)) atTop (𝓝 0) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hnt, hW, hcW, hW0⟩ := exists_wiener_model
  let φ : ℝ≥0 → ℝ≥0 := fun t ↦ t ^ 3
  have hφ_mono : Monotone φ := fun _ _ hst ↦ pow_le_pow_left' hst 3
  have hφ_cont : Continuous φ := continuous_pow 3
  let 𝒢 : Filtration ℝ≥0 mΩ :=
    ⟨fun t ↦ ℱ (φ t), fun _ _ hst ↦ ℱ.mono (hφ_mono hst), fun _ ↦ ℱ.le _⟩
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ W (φ t) ω
  have hM_mg : Martingale M 𝒢 P :=
    ⟨fun t ↦ hW.martingale.stronglyAdapted (φ t),
      fun _ _ hst ↦ hW.martingale.condExp_ae_eq (hφ_mono hst)⟩
  have hM_cont : ∀ ω, Continuous (fun t ↦ M t ω) := fun ω ↦ (hcW ω).comp hφ_cont
  have hM0 : M 0 = 0 := by
    ext ω
    simp [M, φ, hW0]
  have hM_L2 : ∀ t : ℝ≥0, MemLp (M t) 2 P := fun t ↦
    hW.toIsPreBrownianReal.memLp_eval (φ t) ENNReal.ofNat_ne_top
  refine ⟨Ω, mΩ, P, hP, 𝒢, M, hnt, hM_mg, hM_cont, hM0, hM_L2, fun hae ↦ ?_⟩
  let X : ℕ → Ω → ℝ := fun n ω ↦ (M ((n + 1 : ℕ) : ℝ≥0) ω / ((n + 1 : ℕ) : ℝ)) ^ 2
  let Y : ℕ → Ω → ℝ := fun n ω ↦ min (X n ω) 1
  have hX_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X n ω) atTop (𝓝 0) := by
    refine hae.mono fun ω hω ↦ ?_
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h1 := hω.comp hnat
    simpa [X] using h1.pow 2
  have hY_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Y n ω) atTop (𝓝 0) :=
    hX_ae.mono fun ω hω ↦ by
      simpa [Y] using hω.min (tendsto_const_nhds (x := (1 : ℝ)))
  have hY_meas : ∀ n : ℕ, AEStronglyMeasurable (Y n) P := fun n ↦ by
    have hM_meas : Measurable (M ((n + 1 : ℕ) : ℝ≥0)) :=
      ((hM_mg.stronglyAdapted ((n + 1 : ℕ) : ℝ≥0)).mono (𝒢.le _)).measurable
    have hX_meas : Measurable (X n) := (hM_meas.div_const _).pow_const 2
    exact ((continuous_id.min continuous_const).measurable.comp hX_meas).aestronglyMeasurable
  have hY_lim : Tendsto (fun n : ℕ ↦ ∫ ω, Y n ω ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hY_meas
      (integrable_const 1) (fun n ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
        exact min_le_right _ _) hY_ae
  have hY_lower : ∀ n : ℕ, (1 : ℝ) / 24 ≤ ∫ ω, Y n ω ∂P := fun n ↦ by
    set m : ℕ := n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
    let v : ℝ≥0 := φ (m : ℝ≥0)
    have hv_coe : (v : ℝ) = (m : ℝ) ^ 3 := by simp [v, φ]
    have hW_mem4 : MemLp (W v) 4 P :=
      hW.toIsPreBrownianReal.memLp_eval v ENNReal.ofNat_ne_top
    have hEX : ∫ ω, X n ω ∂P = (m : ℝ) := by
      have h1 : ∫ ω, (W v ω) ^ 2 ∂P = (m : ℝ) ^ 3 := by
        calc
          ∫ ω, (W v ω) ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v :=
            HasLaw.integral_comp (hW.hasLaw_eval v) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
          _ = (v : ℝ) := by simp [integral_sq_gaussianReal]
          _ = (m : ℝ) ^ 3 := hv_coe
      have hEq : X n = fun ω ↦ (1 / (m : ℝ) ^ 2) * (W v ω) ^ 2 := by
        ext ω
        simp only [X, M, v, m]
        ring
      rw [hEq, integral_const_mul, h1]
      field_simp [hm_pos.ne']
    have hEX2 : ∫ ω, (X n ω) ^ 2 ∂P = 3 * (m : ℝ) ^ 2 := by
      have h4 : ∫ ω, (W v ω) ^ 4 ∂P = 3 * (v : ℝ) ^ 2 := by
        calc
          ∫ ω, (W v ω) ^ 4 ∂P = ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v :=
            HasLaw.integral_comp (hW.hasLaw_eval v) (f := fun x : ℝ ↦ x ^ 4) (by fun_prop)
          _ = ∫ x : ℝ, (x - 0) ^ 4 ∂gaussianReal 0 v := by simp
          _ = 3 * (v : ℝ) ^ 2 := integral_sub_pow_four_gaussianReal 0 v
      have hEq : (fun ω ↦ (X n ω) ^ 2) = fun ω ↦ (1 / (m : ℝ) ^ 4) * (W v ω) ^ 4 := by
        ext ω
        simp only [X, M, v, m]
        ring
      rw [hEq, integral_const_mul, h4, hv_coe]
      field_simp [hm_pos.ne']
    have hX_int : Integrable (X n) P := by
      have hEq : X n = fun ω ↦ (1 / (m : ℝ) ^ 2) * (W v ω) ^ 2 := by
        ext ω; simp only [X, M, v, m]; ring
      rw [hEq]
      exact ((hM_L2 (m : ℝ≥0)).integrable_sq).const_mul _
    have hX2_int : Integrable (fun ω ↦ (X n ω) ^ 2) P := by
      have hEq : (fun ω ↦ (X n ω) ^ 2) = fun ω ↦ (1 / (m : ℝ) ^ 4) * (W v ω) ^ 4 := by
        ext ω; simp only [X, M, v, m]; ring
      have hnorm4 : (fun ω ↦ ‖W v ω‖ ^ 4) = fun ω ↦ (W v ω) ^ 4 := by
        ext ω
        calc
          ‖W v ω‖ ^ 4 = (|W v ω| ^ 2) ^ 2 := by rw [Real.norm_eq_abs]; ring
          _ = ((W v ω) ^ 2) ^ 2 := by rw [sq_abs]
          _ = (W v ω) ^ 4 := by ring
      rw [hEq]
      exact (hnorm4 ▸ hW_mem4.integrable_norm_pow (by norm_num)).const_mul _
    let A : Set Ω := {ω | (m : ℝ) / 2 < X n ω}
    have hX_meas : Measurable (X n) := by
      have hM_meas : Measurable (M (m : ℝ≥0)) :=
        ((hM_mg.stronglyAdapted (m : ℝ≥0)).mono (𝒢.le _)).measurable
      exact (hM_meas.div_const _).pow_const 2
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hX_meas
    have hsplit : ∫ ω, X n ω ∂P = (∫ ω in A, X n ω ∂P) + (∫ ω in Aᶜ, X n ω ∂P) :=
      (integral_add_compl hA_meas hX_int).symm
    have hAc_le : ∫ ω in Aᶜ, X n ω ∂P ≤ (m : ℝ) / 2 := by
      have h1 : ∫ ω in Aᶜ, X n ω ∂P ≤ ∫ _ in Aᶜ, ((m : ℝ) / 2) ∂P :=
        setIntegral_mono_on hX_int.integrableOn (integrableOn_const (by finiteness))
          hA_meas.compl fun ω hω ↦ le_of_not_gt hω
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      have hprob : P.real Aᶜ ≤ 1 := by
        rw [Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one : P Aᶜ ≤ 1))
      exact h1.trans (mul_le_of_le_one_right (by positivity) hprob)
    have hA_ge : (m : ℝ) / 2 ≤ ∫ ω in A, X n ω ∂P := by linarith
    have hPA_pos : 0 < P.real A := by
      by_contra hle
      push Not at hle
      have hPA0 : P.real A = 0 := le_antisymm hle measureReal_nonneg
      have hPA0' : P A = 0 := (measureReal_eq_zero_iff).mp hPA0
      have hIA0 : ∫ ω in A, X n ω ∂P = 0 := by rw [setIntegral_measure_zero _ hPA0']
      linarith
    set c : ℝ := (∫ ω in A, X n ω ∂P) / P.real A
    have hquad_nn : 0 ≤ ∫ ω in A, (X n ω - c) ^ 2 ∂P :=
      setIntegral_nonneg hA_meas fun ω _ ↦ sq_nonneg _
    have hquad_eq : ∫ ω in A, (X n ω - c) ^ 2 ∂P =
        (∫ ω in A, (X n ω) ^ 2 ∂P) - 2 * c * (∫ ω in A, X n ω ∂P) + c ^ 2 * P.real A := by
      have hid1 : (fun ω ↦ (X n ω - c) ^ 2) =
          fun ω ↦ ((X n ω) ^ 2 - (2 * c) * X n ω) + c ^ 2 := by
        ext ω
        ring
      have h1 : Integrable (fun ω ↦ (X n ω) ^ 2) (P.restrict A) := hX2_int.integrableOn
      have h2 : Integrable (fun ω ↦ (2 * c) * X n ω) (P.restrict A) :=
        (hX_int.const_mul (2 * c)).integrableOn
      have h3 : Integrable (fun _ : Ω ↦ c ^ 2) (P.restrict A) :=
        integrableOn_const (by finiteness)
      calc
        ∫ ω in A, (X n ω - c) ^ 2 ∂P
            = ∫ ω in A, ((X n ω) ^ 2 - (2 * c) * X n ω) + c ^ 2 ∂P := by rw [hid1]
        _ = (∫ ω in A, ((X n ω) ^ 2 - (2 * c) * X n ω) ∂P) + ∫ _ in A, c ^ 2 ∂P :=
              integral_add (h1.sub h2) h3
        _ = ((∫ ω in A, (X n ω) ^ 2 ∂P) - ∫ ω in A, (2 * c) * X n ω ∂P) +
              ∫ _ in A, c ^ 2 ∂P := by rw [integral_sub h1 h2]
        _ = (∫ ω in A, (X n ω) ^ 2 ∂P) - 2 * c * (∫ ω in A, X n ω ∂P) + c ^ 2 * P.real A := by
              rw [integral_const_mul, setIntegral_const, smul_eq_mul]
              ring
    have hcs : ((m : ℝ) / 2) ^ 2 ≤ (∫ ω in A, (X n ω) ^ 2 ∂P) * P.real A := by
      have h1 : (∫ ω in A, X n ω ∂P) ^ 2 ≤ (∫ ω in A, (X n ω) ^ 2 ∂P) * P.real A := by
        have h2 : 0 ≤ (∫ ω in A, (X n ω) ^ 2 ∂P) * P.real A - (∫ ω in A, X n ω ∂P) ^ 2 := by
          have h3 := mul_nonneg (hquad_eq ▸ hquad_nn) hPA_pos.le
          have hc_mul : c * P.real A = ∫ ω in A, X n ω ∂P := div_mul_cancel₀ _ hPA_pos.ne'
          nlinarith [sq (∫ ω in A, X n ω ∂P)]
        linarith
      exact (pow_le_pow_left₀ (by positivity) hA_ge 2).trans h1
    have hsq_le_tot : ∫ ω in A, (X n ω) ^ 2 ∂P ≤ 3 * (m : ℝ) ^ 2 :=
      (setIntegral_le_integral hX2_int (.of_forall fun _ ↦ sq_nonneg _)).trans_eq hEX2
    have hPA_ge : (1 : ℝ) / 12 ≤ P.real A := by
      have h1 : ((m : ℝ) / 2) ^ 2 ≤ (3 * (m : ℝ) ^ 2) * P.real A :=
        hcs.trans (mul_le_mul_of_nonneg_right hsq_le_tot measureReal_nonneg)
      have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
      nlinarith
    have hY_int : Integrable (Y n) P :=
      Integrable.mono' (integrable_const (1 : ℝ)) (hY_meas n) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
        exact min_le_right _ _)
    calc
      (1 : ℝ) / 24 = (1 / 2) * ((1 : ℝ) / 12) := by norm_num
      _ ≤ (1 / 2) * P.real A := mul_le_mul_of_nonneg_left hPA_ge (by norm_num)
      _ = ∫ _ in A, (1 / 2 : ℝ) ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in A, Y n ω ∂P :=
        setIntegral_mono_on (integrableOn_const (by finiteness)) hY_int.integrableOn hA_meas
          fun ω hω ↦ le_min (by linarith [show (m : ℝ) / 2 < X n ω from hω]) (by norm_num)
      _ ≤ ∫ ω, Y n ω ∂P :=
        setIntegral_le_integral hY_int (.of_forall fun _ ↦ le_min (sq_nonneg _) zero_le_one)
  have h0_ge : (1 : ℝ) / 24 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hY_lim (Eventually.of_forall hY_lower)
  norm_num at h0_ge

end Witnesses
end ProbabilityTheory
end
end
