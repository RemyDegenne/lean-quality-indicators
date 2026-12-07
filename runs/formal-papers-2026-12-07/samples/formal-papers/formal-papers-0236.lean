public section

noncomputable section

namespace Papers.arxiv_2103_06448

open Filter InnerProductSpace MeasureTheory Metric Module Real Set TauCeti

open scoped Topology

section SlowOscillationProfile

theorem lem_slow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {g : ℝ → ℝ} (hg_c2 : ContDiffOn ℝ 2 g (Set.Ici 0))
    (hg_per : ∀ τ ≥ 0, g (τ + 2 * Real.pi) = g τ)
    (hg_nc : ∃ τ₁ ≥ 0, ∃ τ₂ ≥ 0, g τ₁ ≠ g τ₂) :
    HasSlowOscillation (slowOscLogProfile E g) ∧
      ContinuousOn (slowOscLogProfile E g) (Set.Ici 0) ∧
      MemLp (slowOscLogProfile E g) ⊤ (volume.restrict (Set.Ici 0)) ∧
      (∀ τ ≥ 0, originBallAverage (radialInitialData E (slowOscLogProfile E g)) τ =
        g (Real.log (τ + 1))) ∧
      oscP (radialInitialData E (slowOscLogProfile E g)) = Filter.liminf g Filter.atTop ∧
      oscQ (radialInitialData E (slowOscLogProfile E g)) = Filter.limsup g Filter.atTop ∧
      Filter.liminf g Filter.atTop < Filter.limsup g Filter.atTop ∧
      oscAlpha (radialInitialData E (slowOscLogProfile E g)) <
        oscBeta (radialInitialData E (slowOscLogProfile E g)) := by
  have hs_ud : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  let g' : ℝ → ℝ := derivWithin g (Set.Ici 0)
  let g'' : ℝ → ℝ := derivWithin g' (Set.Ici 0)
  have hg_c1 : ContDiffOn ℝ 1 g (Set.Ici 0) := hg_c2.of_le (by norm_num)
  have hg_cont : ContinuousOn g (Set.Ici 0) := hg_c2.continuousOn
  have hg'_c1 : ContDiffOn ℝ 1 g' (Set.Ici 0) := hg_c2.derivWithin hs_ud (by norm_num)
  have hg'_cont : ContinuousOn g' (Set.Ici 0) := hg'_c1.continuousOn
  have hg''_cont : ContinuousOn g'' (Set.Ici 0) := hg'_c1.continuousOn_derivWithin hs_ud le_rfl
  have hg'_per := derivWithin_Ici_two_pi_periodic hg_c1 hg_per
  have hg''_per := derivWithin_Ici_two_pi_periodic hg'_c1 hg'_per
  obtain ⟨M₀, _, hg_le⟩ := exists_abs_le_of_continuousOn_two_pi_periodic hg_cont hg_per
  obtain ⟨M₁, hM₁, hg'_le⟩ := exists_abs_le_of_continuousOn_two_pi_periodic hg'_cont hg'_per
  obtain ⟨M₂, _, hg''_le⟩ := exists_abs_le_of_continuousOn_two_pi_periodic hg''_cont hg''_per
  have hd_log : ∀ {τ : ℝ}, 0 < τ → HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (τ + 1)⁻¹ τ :=
    fun {τ} hτ ↦ (((hasDerivAt_id' τ).add_const 1).log (by linarith)).congr_deriv (by simp)
  have hd_comp : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 1 f (Set.Ici 0) → ∀ {τ : ℝ}, 0 < τ →
      HasDerivAt (fun s ↦ f (Real.log (s + 1)))
        (derivWithin f (Set.Ici 0) (Real.log (τ + 1)) * (τ + 1)⁻¹) τ := by
    intro f hf τ hτ
    have hl : 0 < Real.log (τ + 1) := Real.log_pos (by linarith)
    have hdf : HasDerivAt f (derivWithin f (Set.Ici 0) (Real.log (τ + 1))) (Real.log (τ + 1)) := by
      have h := (((hf.differentiableOn one_ne_zero) _ hl.le).differentiableAt
        (Ici_mem_nhds hl)).hasDerivAt
      rwa [← derivWithin_of_mem_nhds (Ici_mem_nhds hl)] at h
    exact hdf.comp τ (hd_log hτ)
  have hcomp_deriv : ∀ {τ : ℝ}, 0 < τ →
      HasDerivAt (fun s ↦ g (Real.log (s + 1))) (g' (Real.log (τ + 1)) * (τ + 1)⁻¹) τ :=
    fun hτ ↦ hd_comp hg_c1 hτ
  have hφ_pos_eq : ∀ {τ : ℝ}, 0 < τ →
      slowOscLogProfile E g τ =
        (τ / (Module.finrank ℝ E : ℝ)) * (g' (Real.log (τ + 1)) / (τ + 1)) +
          g (Real.log (τ + 1)) := fun hτ ↦ by
    rw [slowOscLogProfile_apply, (hcomp_deriv hτ).deriv]; ring
  have hlog_add_one : ContinuousOn (fun τ : ℝ ↦ Real.log (τ + 1)) (Set.Ici 0) :=
    Real.continuousOn_log.comp (continuous_id'.add continuous_const).continuousOn
      fun τ hτ ↦ (by linarith [Set.mem_Ici.mp hτ] : (0 : ℝ) < τ + 1).ne'
  have hG_cont : ContinuousOn (fun τ : ℝ ↦ g (Real.log (τ + 1))) (Set.Ici 0) :=
    hg_cont.comp hlog_add_one fun τ hτ ↦ Real.log_nonneg (by linarith [Set.mem_Ici.mp hτ])
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hφ_cont : ContinuousOn (slowOscLogProfile E g) (Set.Ici 0) := by
    intro τ hτ
    rcases (Set.mem_Ici.mp hτ).eq_or_lt with rfl | hτ_pos
    · have hlin : Filter.Tendsto (fun s : ℝ ↦ (M₁ / (Module.finrank ℝ E : ℝ)) * s)
          (𝓝 0) (𝓝 0) := by
        simpa only [mul_zero, id_eq] using
          (tendsto_const_nhds (x := M₁ / (Module.finrank ℝ E : ℝ))).mul
            (tendsto_id : Filter.Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
      have hdiff_zero : Filter.Tendsto
          (fun s : ℝ ↦ slowOscLogProfile E g s - g (Real.log (s + 1)))
          (𝓝[Set.Ici 0] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (hlin.mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
        rw [Real.norm_eq_abs]; rcases hs.eq_or_lt with rfl | hs_pos
        · simp
        · rw [hφ_pos_eq hs_pos, add_sub_cancel_right, abs_mul, abs_div, abs_div,
            abs_of_nonneg hs_pos.le, abs_of_pos hn_pos, abs_of_pos (by linarith : (0 : ℝ) < s + 1)]
          have h1 := hg'_le _ (Real.log_nonneg (by linarith : 1 ≤ s + 1))
          have h2 : (1 : ℝ) ≤ s + 1 := by linarith
          calc (s / (Module.finrank ℝ E : ℝ)) * (|g' (Real.log (s + 1))| / (s + 1))
              ≤ (s / (Module.finrank ℝ E : ℝ)) * (M₁ / 1) := by gcongr
            _ = (M₁ / (Module.finrank ℝ E : ℝ)) * s := by ring
      have hsum := hdiff_zero.add (by
        simpa [Real.log_one] using (hG_cont 0 (Set.mem_Ici.mpr le_rfl)).tendsto)
      simp only [sub_add_cancel, zero_add] at hsum
      rw [ContinuousWithinAt, show slowOscLogProfile E g 0 = g 0 by simp]; exact hsum
    · have hIoi_cont : ContinuousOn
          (fun s : ℝ ↦ (s / (Module.finrank ℝ E : ℝ)) * (g' (Real.log (s + 1)) / (s + 1)) +
            g (Real.log (s + 1))) (Set.Ioi 0) :=
        ((continuousOn_id.div_const _).mul
          ((hg'_cont.comp (hlog_add_one.mono Set.Ioi_subset_Ici_self)
            fun s hs ↦ Real.log_nonneg (by linarith [Set.mem_Ioi.mp hs])).div
            (continuous_id'.add continuous_const).continuousOn
            fun s hs ↦ (by linarith [Set.mem_Ioi.mp hs] : (0 : ℝ) < s + 1).ne')).add
          (hG_cont.mono Set.Ioi_subset_Ici_self)
      exact ((hIoi_cont.continuousAt (Ioi_mem_nhds hτ_pos)).congr
        (Filter.eventually_of_mem (Ioi_mem_nhds hτ_pos)
          fun s hs ↦ (hφ_pos_eq hs).symm)).continuousWithinAt
  have hφ_bdd : MemLp (slowOscLogProfile E g) ⊤ (volume.restrict (Set.Ici 0)) := by
    refine (PDE.memLp_top_Ici_iff_exists_abs_le hφ_cont).mpr
      ⟨M₁ / (Module.finrank ℝ E : ℝ) + M₀, by positivity, fun τ hτ ↦ ?_⟩
    rcases hτ.eq_or_lt with rfl | hτ_pos
    · simpa using (hg_le 0 le_rfl).trans (le_add_of_nonneg_left (by positivity))
    · rw [hφ_pos_eq hτ_pos]
      have hterm : |(τ / (Module.finrank ℝ E : ℝ)) * (g' (Real.log (τ + 1)) / (τ + 1))| ≤
          M₁ / (Module.finrank ℝ E : ℝ) := by
        rw [abs_mul, abs_div, abs_div, abs_of_nonneg hτ_pos.le, abs_of_pos hn_pos,
          abs_of_pos (by linarith : (0 : ℝ) < τ + 1)]
        have hratio : τ / (τ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hg'b := hg'_le _ (Real.log_nonneg (by linarith : 1 ≤ τ + 1))
        calc (τ / (Module.finrank ℝ E : ℝ)) * (|g' (Real.log (τ + 1))| / (τ + 1))
            = (τ / (τ + 1)) * |g' (Real.log (τ + 1))| / (Module.finrank ℝ E : ℝ) := by ring
          _ ≤ 1 * M₁ / (Module.finrank ℝ E : ℝ) := by gcongr
          _ = M₁ / (Module.finrank ℝ E : ℝ) := by ring
      exact (abs_add_le _ _).trans (add_le_add hterm (hg_le _ (Real.log_nonneg (by linarith))))
  have hφ_slow : HasSlowOscillation (slowOscLogProfile E g) := by
    rw [hasSlowOscillation_iff]
    set C : ℝ := (1 + (Module.finrank ℝ E : ℝ)⁻¹) * M₁ + (Module.finrank ℝ E : ℝ)⁻¹ * (M₂ + M₁)
    refine ⟨C, by positivity, Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ ?_⟩
    have hτ1 : 0 < τ + 1 := by linarith
    have hl : 0 < Real.log (τ + 1) := Real.log_pos (by linarith)
    have hd_rat : HasDerivAt (fun s : ℝ ↦ s / (s + 1))
        ((1 * (τ + 1) - τ * 1) / (τ + 1) ^ 2) τ :=
      (hasDerivAt_id' τ).div ((hasDerivAt_id' τ).add_const 1) hτ1.ne'
    set v := g' (Real.log (τ + 1)); set w := g'' (Real.log (τ + 1))
    have hd_sum : HasDerivAt
        (fun s : ℝ ↦ (Module.finrank ℝ E : ℝ)⁻¹ * ((s / (s + 1)) * g' (Real.log (s + 1))) +
          g (Real.log (s + 1)))
        ((1 + (Module.finrank ℝ E : ℝ)⁻¹) * (v / (τ + 1)) +
          (Module.finrank ℝ E : ℝ)⁻¹ * ((w - v) * (τ / (τ + 1) ^ 2))) τ := by
      refine (((hd_rat.mul (hd_comp hg'_c1 hτ)).const_mul (Module.finrank ℝ E : ℝ)⁻¹).add
        (hcomp_deriv hτ)).congr_deriv ?_
      dsimp only [v, w]; field_simp [hn_pos.ne', hτ1.ne']; ring
    have heq_nhds :
        (fun s : ℝ ↦ (Module.finrank ℝ E : ℝ)⁻¹ * ((s / (s + 1)) * g' (Real.log (s + 1))) +
          g (Real.log (s + 1))) =ᶠ[𝓝 τ] slowOscLogProfile E g :=
      Filter.eventually_of_mem (Ioi_mem_nhds hτ) fun s hs ↦ by rw [hφ_pos_eq hs]; ring
    have hd_φ := hd_sum.congr_of_eventuallyEq heq_nhds.symm
    refine ⟨hd_φ.differentiableAt, ?_⟩; rw [hd_φ.deriv]
    have hinv1 : (τ + 1)⁻¹ ≤ τ⁻¹ := inv_anti₀ hτ (by linarith)
    have hinv2 : τ / (τ + 1) ^ 2 ≤ τ⁻¹ := by
      rw [← one_div]
      exact (div_le_div_iff₀ (sq_pos_of_pos hτ1) hτ).mpr (by nlinarith [sq_nonneg (τ - 1)])
    have hwv : |w - v| ≤ M₂ + M₁ :=
      (abs_sub w v).trans (add_le_add (hg''_le _ hl.le) (hg'_le _ hl.le))
    have hv1 : |v| ≤ M₁ := hg'_le _ hl.le
    calc |(1 + (Module.finrank ℝ E : ℝ)⁻¹) * (v / (τ + 1)) +
          (Module.finrank ℝ E : ℝ)⁻¹ * ((w - v) * (τ / (τ + 1) ^ 2))|
        ≤ (1 + (Module.finrank ℝ E : ℝ)⁻¹) * (|v| * (τ + 1)⁻¹) +
            (Module.finrank ℝ E : ℝ)⁻¹ * (|w - v| * (τ / (τ + 1) ^ 2)) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_div,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + (Module.finrank ℝ E : ℝ)⁻¹),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ)⁻¹),
            abs_of_pos hτ1, abs_of_nonneg (div_nonneg hτ.le (sq_nonneg _)), div_eq_mul_inv]
      _ ≤ (1 + (Module.finrank ℝ E : ℝ)⁻¹) * (M₁ * τ⁻¹) +
            (Module.finrank ℝ E : ℝ)⁻¹ * ((M₂ + M₁) * τ⁻¹) := by gcongr
      _ = C / τ := by rw [div_eq_mul_inv]; dsimp only [C]; ring
  have hH_eq : ∀ τ ≥ 0,
      originBallAverage (radialInitialData E (slowOscLogProfile E g)) τ =
        g (Real.log (τ + 1)) := fun τ hτ ↦
    originBallAverage_radial_eq_of_ode hG_cont (fun r hr ↦ (hcomp_deriv hr).differentiableAt)
      hφ_cont (by simp) (fun r _ ↦ by rw [slowOscLogProfile_apply]) hτ
  have h_liminf_g : Filter.liminf g Filter.atTop = sInf (g '' Set.Icc 0 (2 * Real.pi)) :=
    liminf_comp_unbounded_periodic (ω := id) Real.two_pi_pos hg_cont hg_per
      ⟨0, continuousOn_id⟩ Filter.tendsto_id
  have h_limsup_g : Filter.limsup g Filter.atTop = sSup (g '' Set.Icc 0 (2 * Real.pi)) :=
    limsup_comp_unbounded_periodic (ω := id) Real.two_pi_pos hg_cont hg_per
      ⟨0, continuousOn_id⟩ Filter.tendsto_id
  have hω_top : Filter.Tendsto (fun τ : ℝ ↦ Real.log (τ + 1)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.tendsto_id.atTop_add tendsto_const_nhds)
  have hp_eq : oscP (radialInitialData E (slowOscLogProfile E g)) = Filter.liminf g Filter.atTop :=
    (oscP_eq_of_eqOn_Ici hH_eq).trans ((liminf_comp_unbounded_periodic Real.two_pi_pos hg_cont
      hg_per ⟨0, hlog_add_one⟩ hω_top).trans h_liminf_g.symm)
  have hq_eq : oscQ (radialInitialData E (slowOscLogProfile E g)) = Filter.limsup g Filter.atTop :=
    (oscQ_eq_of_eqOn_Ici hH_eq).trans ((limsup_comp_unbounded_periodic Real.two_pi_pos hg_cont
      hg_per ⟨0, hlog_add_one⟩ hω_top).trans h_limsup_g.symm)
  have hlt_g : Filter.liminf g Filter.atTop < Filter.limsup g Filter.atTop := by
    rw [h_liminf_g, h_limsup_g]
    exact sInf_lt_sSup_of_periodic_nonconstant Real.two_pi_pos hg_cont hg_per hg_nc
  have hlt_αβ : oscAlpha (radialInitialData E (slowOscLogProfile E g)) <
      oscBeta (radialInitialData E (slowOscLogProfile E g)) := by
    refine (oscAlpha_lt_oscBeta_iff (continuous_radialInitialData (E := E) hφ_cont)
      (memLp_radialInitialData_top (E := E) hφ_cont hφ_bdd)).mpr ?_
    rw [hp_eq, hq_eq]; exact hlt_g
  exact ⟨hφ_slow, hφ_cont, hφ_bdd, hH_eq, hp_eq, hq_eq, hlt_g, hlt_αβ⟩

end SlowOscillationProfile
end Papers.arxiv_2103_06448
end
end
