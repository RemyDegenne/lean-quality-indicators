public noncomputable section

open Bundle Filter Function Manifold Matrix MeasureTheory Module Set TauCeti Topology

open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_1501_00793

section ClassA8Flow

theorem exists_ricciFlowWeightsA8 {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ∃ δ > 0, ∃ w : ℝ → ℝ × ℝ × ℝ × ℝ,
      (∀ t ∈ Ioi (-δ), 0 < (w t).1 ∧ 0 < (w t).2.1 ∧ 0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2) ∧
      ((w 0).1 = lam1 ∧ (w 0).2.1 = lam2 ∧ (w 0).2.2.1 = lam3 ∧ (w 0).2.2.2 = lam4) ∧
      (ContDiffOn ℝ ∞ (fun t ↦ (w t).1) (Ioi (-δ)) ∧
        ContDiffOn ℝ ∞ (fun t ↦ (w t).2.1) (Ioi (-δ)) ∧
        ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.1) (Ioi (-δ)) ∧
        ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.2) (Ioi (-δ))) ∧
      (∀ t ∈ Ioi (-δ),
        HasDerivAt (fun s ↦ (w s).1) ((w t).2.2.1 / (w t).2.1 + (w t).2.1 / (w t).2.2.1 - 2) t ∧
        HasDerivAt (fun s ↦ (w s).2.1)
          (-(w t).2.1 ^ 2 / ((w t).1 * (w t).2.2.1) + (w t).2.2.1 / (w t).1 +
            (w t).2.2.2 / (w t).2.2.1) t ∧
        HasDerivAt (fun s ↦ (w s).2.2.1)
          (-(w t).2.2.1 ^ 2 / ((w t).1 * (w t).2.1) + (w t).2.1 / (w t).1 +
            (w t).2.2.2 / (w t).2.1) t ∧
        HasDerivAt (fun s ↦ (w s).2.2.2) (-(w t).2.2.2 ^ 2 / ((w t).2.1 * (w t).2.2.1)) t) ∧
      (∀ t ∈ Ioi (-δ),
        (w t).2.2.2 = lam4 * (1 + 3 * lam4 / (lam2 * lam3) * t) ^ (-(1 / 3 : ℝ)) ∧
        (w t).2.1 * (w t).2.2.1 * (w t).2.2.2 ^ 2 = lam2 * lam3 * lam4 ^ 2 ∧
        (w t).1 * (w t).2.2.2 * ((w t).2.1 + (w t).2.2.1) = lam1 * lam4 * (lam2 + lam3)) ∧
      Tendsto (fun t ↦ (w t).1) atTop
        (𝓝 (lam1 * (lam2 + lam3) / (2 * Real.sqrt (lam2 * lam3)))) ∧
      Tendsto (fun t ↦ (w t).2.1 / (w t).2.2.1) atTop (𝓝 1) := by
  obtain ⟨δ₀, hδ₀, R, hR_pos, hR0, hR_smooth, hR_deriv, hR_tendsto⟩ :=
    a8_exists_ratio_curve h1 h2 h3
  set k4 : ℝ := lam1 * (lam2 + lam3) / Real.sqrt (lam2 * lam3)
  have hk4 : 0 < k4 := div_pos (mul_pos h1 (add_pos h2 h3)) (Real.sqrt_pos.mpr (mul_pos h2 h3))
  set β : ℝ := 3 * lam4 / (lam2 * lam3)
  have hβ : 0 < β := by positivity
  let δ := min δ₀ (1 / (2 * β))
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hsub₀ : Ioi (-δ) ⊆ Ioi (-δ₀) := Ioi_subset_Ioi (neg_le_neg (min_le_left _ _))
  have hsubβ : Ioi (-δ) ⊆ Ioi (-1 / β) := Ioi_subset_Ioi (by
    rw [neg_div, neg_le_neg_iff]
    have hle : δ ≤ 1 / (2 * β) := min_le_right _ _
    have h12 : 1 / (2 * β) ≤ 1 / β := by rw [div_le_div_iff₀ (by positivity) hβ]; nlinarith
    linarith)
  set K : ℝ := lam2 * lam3 * lam4 ^ 2
  have hK : 0 < K := by positivity
  let D : ℝ → ℝ := fun t ↦ lam4 * (1 + β * t) ^ (-(1 / 3 : ℝ))
  let A : ℝ → ℝ := fun t ↦ k4 * Real.sqrt (R t) / (R t + 1)
  let B : ℝ → ℝ := fun t ↦ Real.sqrt (K * R t) / D t
  let C : ℝ → ℝ := fun t ↦ Real.sqrt (K / R t) / D t
  have hR_t_pos : ∀ t ∈ Ioi (-δ), 0 < R t := fun t ht ↦ hR_pos t (hsub₀ ht)
  have hD_pos : ∀ t ∈ Ioi (-δ), 0 < D t := fun t ht ↦ by
    have hlin : 0 < 1 + β * t := by
      have : -1 / β < t := hsubβ ht; rw [div_lt_iff₀ hβ] at this; linarith
    exact mul_pos h4 (Real.rpow_pos_of_pos hlin _)
  have hA_pos : ∀ t ∈ Ioi (-δ), 0 < A t := fun t ht ↦
    div_pos (mul_pos hk4 (Real.sqrt_pos.mpr (hR_t_pos t ht))) (by linarith [hR_t_pos t ht])
  have hB_pos : ∀ t ∈ Ioi (-δ), 0 < B t := fun t ht ↦
    div_pos (Real.sqrt_pos.mpr (mul_pos hK (hR_t_pos t ht))) (hD_pos t ht)
  have hC_pos : ∀ t ∈ Ioi (-δ), 0 < C t := fun t ht ↦
    div_pos (Real.sqrt_pos.mpr (div_pos hK (hR_t_pos t ht))) (hD_pos t ht)
  have hR_t_smooth : ContDiffOn ℝ ∞ R (Ioi (-δ)) := hR_smooth.mono hsub₀
  have hD_smooth : ContDiffOn ℝ ∞ D (Ioi (-δ)) :=
    contDiffOn_const.mul ((contDiffOn_linear_rpow hβ).mono hsubβ)
  have hA_smooth : ContDiffOn ℝ ∞ A (Ioi (-δ)) :=
    (contDiffOn_const.mul (hR_t_smooth.sqrt fun t ht ↦ (hR_t_pos t ht).ne')).div
      (hR_t_smooth.add contDiffOn_const) fun t ht ↦ by linarith [hR_t_pos t ht]
  have hB_smooth : ContDiffOn ℝ ∞ B (Ioi (-δ)) :=
    ((contDiffOn_const.mul hR_t_smooth).sqrt fun t ht ↦ (mul_pos hK (hR_t_pos t ht)).ne').div
      hD_smooth fun t ht ↦ (hD_pos t ht).ne'
  have hC_smooth : ContDiffOn ℝ ∞ C (Ioi (-δ)) :=
    ((contDiffOn_const.div hR_t_smooth fun t ht ↦ (hR_t_pos t ht).ne').sqrt
      fun t ht ↦ (div_pos hK (hR_t_pos t ht)).ne').div hD_smooth fun t ht ↦ (hD_pos t ht).ne'
  have hBCD2 : ∀ t ∈ Ioi (-δ), B t * C t * (D t) ^ 2 = K := fun t ht ↦ by
    dsimp only [B, C]; have hD0 := (hD_pos t ht).ne'; have hR0t := (hR_t_pos t ht).ne'
    have hprod_eq : (K * R t) * (K / R t) = K ^ 2 := by field_simp [hR0t]
    rw [div_mul_div_comm, ← sq, div_mul_cancel₀ _ (pow_ne_zero 2 hD0),
      ← Real.sqrt_mul (mul_pos hK (hR_t_pos t ht)).le, hprod_eq, Real.sqrt_sq hK.le]
  have hBC_ratio : ∀ t ∈ Ioi (-δ), B t / C t = R t := fun t ht ↦ by
    dsimp only [B, C]; have hR0t := (hR_t_pos t ht).ne'
    have hdiv_eq : (K * R t) / (K / R t) = (R t) ^ 2 := by field_simp [hK.ne', hR0t]
    rw [div_div_div_cancel_right₀ (hD_pos t ht).ne',
      ← Real.sqrt_div (mul_pos hK (hR_t_pos t ht)).le, hdiv_eq, Real.sqrt_sq (hR_t_pos t ht).le]
  have hD_deriv : ∀ t ∈ Ioi (-δ), HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t := fun t ht ↦ by
    have hlin : 0 < 1 + β * t := by
      have : -1 / β < t := hsubβ ht; rw [div_lt_iff₀ hβ] at this; linarith
    refine ((hasDerivAt_linear_rpow hβ (hsubβ ht)).const_mul lam4).congr_deriv ?_
    have hBC : B t * C t = K / (D t) ^ 2 := by
      have hD0 := (hD_pos t ht).ne'; rw [eq_div_iff (pow_ne_zero 2 hD0)]; exact hBCD2 t ht
    have hp1 : (1 + β * t) ^ (-(1 / 3 : ℝ) - 1) = ((1 + β * t) ^ (-(1 / 3 : ℝ))) ^ 4 := by
      rw [← Real.rpow_natCast ((1 + β * t) ^ (-(1 / 3 : ℝ))) 4, ← Real.rpow_mul hlin.le]
      congr 1; norm_num
    have hD_fourth : (D t) ^ 4 = lam4 ^ 4 * ((1 + β * t) ^ (-(1 / 3 : ℝ))) ^ 4 := by
      dsimp only [D]; ring
    have hrp_ne : (1 + β * t) ^ (-(1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hlin _).ne'
    rw [hBC, div_div_eq_mul_div, show -(D t) ^ 2 * (D t) ^ 2 = -(D t) ^ 4 by ring]
    change lam4 * (-(1 / 3 : ℝ) * β * (1 + β * t) ^ (-(1 / 3 : ℝ) - 1)) = -(D t) ^ 4 / K
    rw [hp1, hD_fourth]; dsimp only [β, K]; field_simp [h2.ne', h3.ne', h4.ne', hrp_ne]
  have hR_deriv_2 : ∀ t ∈ Ioi (-δ), HasDerivAt R (2 * (1 - (R t) ^ 2) / A t) t := fun t ht ↦ by
    refine (hR_deriv t (hsub₀ ht)).congr_deriv ?_
    have hRt := hR_t_pos t ht
    dsimp only [A]
    field_simp [hk4.ne', (Real.sqrt_pos.mpr hRt).ne', (by linarith : R t + 1 ≠ 0)]
  have hA_deriv : ∀ t ∈ Ioi (-δ), HasDerivAt A (C t / B t + B t / C t - 2) t := fun t ht ↦ by
    have hRt := hR_t_pos t ht; have hsq_r := Real.sqrt_pos.mpr hRt
    have hnum_d : HasDerivAt (fun s ↦ k4 * Real.sqrt (R s))
        (k4 * ((2 * (1 - (R t) ^ 2) * (R t + 1) / (k4 * Real.sqrt (R t))) /
          (2 * Real.sqrt (R t)))) t :=
      ((hR_deriv t (hsub₀ ht)).sqrt hRt.ne').const_mul k4
    have hden_d : HasDerivAt (fun s ↦ R s + 1)
        (2 * (1 - (R t) ^ 2) * (R t + 1) / (k4 * Real.sqrt (R t))) t :=
      (hR_deriv t (hsub₀ ht)).add_const 1
    refine (hnum_d.div hden_d (by linarith)).congr_deriv ?_
    have h1_eq : (k4 * ((2 * (1 - (R t) ^ 2) * (R t + 1) / (k4 * Real.sqrt (R t))) /
        (2 * Real.sqrt (R t))) * (R t + 1) -
        k4 * Real.sqrt (R t) * (2 * (1 - (R t) ^ 2) * (R t + 1) / (k4 * Real.sqrt (R t)))) /
        (R t + 1) ^ 2 = R t + 1 / R t - 2 := by
      have hsq : Real.sqrt (R t) ^ 2 = R t := Real.sq_sqrt hRt.le
      field_simp [hRt.ne', hk4.ne', hsq_r.ne', (by linarith : R t + 1 ≠ 0)]
      rw [hsq]; ring
    rw [h1_eq, ← hBC_ratio t ht]
    field_simp [(hB_pos t ht).ne', (hC_pos t ht).ne']; ring
  have hB_deriv : ∀ t ∈ Ioi (-δ),
      HasDerivAt B (-(B t) ^ 2 / (A t * C t) + C t / A t + D t / C t) t := fun t ht ↦ by
    have hAt := (hA_pos t ht).ne'; have hBt := (hB_pos t ht).ne'
    have hCt := (hC_pos t ht).ne'; have hDt := (hD_pos t ht).ne'
    have hKR : 0 < K * R t := mul_pos hK (hR_t_pos t ht)
    have hsq_d : HasDerivAt (fun s ↦ Real.sqrt (K * R s))
        (K * (2 * (1 - (R t) ^ 2) / A t) / (2 * Real.sqrt (K * R t))) t := by
      refine (((hR_deriv_2 t ht).const_mul K).sqrt hKR.ne').congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr hKR).ne']
    refine (hsq_d.div (hD_deriv t ht) hDt).congr_deriv ?_
    have hbr := hBC_ratio t ht; have hbcd := hBCD2 t ht
    have hsq_eq : Real.sqrt (K * R t) = B t * D t := by dsimp only [B]; rw [div_mul_cancel₀ _ hDt]
    rw [hsq_eq, ← hbr, ← hbcd]; clear_value A B C D
    field_simp [hAt, hBt, hCt, hDt]; ring
  have hC_deriv : ∀ t ∈ Ioi (-δ),
      HasDerivAt C (-(C t) ^ 2 / (A t * B t) + B t / A t + D t / B t) t := fun t ht ↦ by
    have hAt := (hA_pos t ht).ne'; have hBt := (hB_pos t ht).ne'
    have hCt := (hC_pos t ht).ne'; have hDt := (hD_pos t ht).ne'
    have hKR : 0 < K / R t := div_pos hK (hR_t_pos t ht)
    have hdiv_d : HasDerivAt (fun s ↦ K / R s)
        (-K * (2 * (1 - (R t) ^ 2) / A t) / (R t) ^ 2) t := by
      refine ((hasDerivAt_const t K).div (hR_deriv_2 t ht) (hR_t_pos t ht).ne').congr_deriv ?_
      field_simp [hAt, (hR_t_pos t ht).ne']; ring
    have hsq_d : HasDerivAt (fun s ↦ Real.sqrt (K / R s))
        ((-K * (2 * (1 - (R t) ^ 2) / A t) / (R t) ^ 2) / (2 * Real.sqrt (K / R t))) t := by
      refine (hdiv_d.sqrt hKR.ne').congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr hKR).ne']
    refine (hsq_d.div (hD_deriv t ht) hDt).congr_deriv ?_
    have hbr := hBC_ratio t ht; have hbcd := hBCD2 t ht
    have hsq2_eq : Real.sqrt (K / R t) = C t * D t := by dsimp only [C]; rw [div_mul_cancel₀ _ hDt]
    rw [hsq2_eq, ← hbr, ← hbcd]; clear_value A B C D
    field_simp [hAt, hBt, hCt, hDt]; ring
  have h0_mem : (0 : ℝ) ∈ Ioi (-δ) := neg_lt_zero.mpr hδ
  have hD0 : D 0 = lam4 := by simp [D]
  have hB0 : B 0 = lam2 := by
    dsimp only [B]; rw [hR0, hD0]
    have hval : K * (lam2 / lam3) = (lam2 * lam4) ^ 2 := by dsimp only [K]; field_simp [h3.ne']
    rw [hval, Real.sqrt_sq (mul_pos h2 h4).le, mul_div_cancel_right₀ _ h4.ne']
  have hC0 : C 0 = lam3 := by
    dsimp only [C]; rw [hR0, hD0]
    have hval : K / (lam2 / lam3) = (lam3 * lam4) ^ 2 := by
      dsimp only [K]; field_simp [h2.ne', h3.ne']
    rw [hval, Real.sqrt_sq (mul_pos h3 h4).le, mul_div_cancel_right₀ _ h4.ne']
  have hA0 : A 0 = lam1 := by
    dsimp only [A, k4]; rw [hR0, Real.sqrt_div h2.le, Real.sqrt_mul h2.le]
    have hs2 := Real.sqrt_pos.mpr h2
    have hnum : (lam1 * (lam2 + lam3) / (Real.sqrt lam2 * Real.sqrt lam3)) *
        (Real.sqrt lam2 / Real.sqrt lam3) = lam1 * (lam2 + lam3) / lam3 := by
      calc (lam1 * (lam2 + lam3) / (Real.sqrt lam2 * Real.sqrt lam3)) *
            (Real.sqrt lam2 / Real.sqrt lam3)
          = lam1 * (lam2 + lam3) * Real.sqrt lam2 /
              (Real.sqrt lam2 * (Real.sqrt lam3 * Real.sqrt lam3)) := by ring
        _ = lam1 * (lam2 + lam3) * Real.sqrt lam2 / (Real.sqrt lam2 * lam3) := by
            rw [Real.mul_self_sqrt h3.le]
        _ = lam1 * (lam2 + lam3) / lam3 := by field_simp [hs2.ne']
    rw [hnum]; field_simp [h3.ne', (add_pos h2 h3).ne']
  have hode_all : ∀ t ∈ Ioi (-δ),
      HasDerivAt A (C t / B t + B t / C t - 2) t ∧
      HasDerivAt B (-(B t) ^ 2 / (A t * C t) + C t / A t + D t / C t) t ∧
      HasDerivAt C (-(C t) ^ 2 / (A t * B t) + B t / A t + D t / B t) t ∧
      HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t :=
    fun t ht ↦ ⟨hA_deriv t ht, hB_deriv t ht, hC_deriv t ht, hD_deriv t ht⟩
  have hADBC : ∀ t ∈ Ioi (-δ), A t * D t * (B t + C t) = lam1 * lam4 * (lam2 + lam3) := by
    intro t ht
    rw [a8_conserved_ADBC isOpen_Ioi (convex_Ioi (-δ))
      (fun τ hτ ↦ (hA_pos τ hτ).ne') (fun τ hτ ↦ (hB_pos τ hτ).ne')
      (fun τ hτ ↦ (hC_pos τ hτ).ne') hode_all h0_mem ht, hA0, hB0, hC0, hD0]
  have hBC_tendsto : Tendsto (fun t ↦ B t / C t) atTop (𝓝 1) :=
    hR_tendsto.congr'
      ((eventually_gt_atTop (-δ)).mono fun t ht ↦ (hBC_ratio t ht).symm)
  have hA_lim : Tendsto A atTop (𝓝 (lam1 * (lam2 + lam3) / (2 * Real.sqrt (lam2 * lam3)))) := by
    have hq := ((tendsto_const_nhds (x := k4)).mul hR_tendsto.sqrt).div
      (hR_tendsto.add_const 1) (by norm_num : (1 : ℝ) + 1 ≠ 0)
    rw [Real.sqrt_one, mul_one] at hq
    convert hq using 2; dsimp only [k4]; ring
  refine ⟨δ, hδ, fun t ↦ (A t, B t, C t, D t),
    fun t ht ↦ ⟨hA_pos t ht, hB_pos t ht, hC_pos t ht, hD_pos t ht⟩,
    ⟨hA0, hB0, hC0, hD0⟩, ⟨hA_smooth, hB_smooth, hC_smooth, hD_smooth⟩,
    hode_all, fun t ht ↦ ⟨rfl, hBCD2 t ht, hADBC t ht⟩, hA_lim, hBC_tendsto⟩

end ClassA8Flow
end Papers.arxiv_1501_00793
end
