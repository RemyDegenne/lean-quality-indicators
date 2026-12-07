@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology

open scoped ContDiff FourierTransform Real

namespace HeisenbergGroupN

section HeatEquation

theorem heatEq_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    deriv (fun s : ℝ ↦ heisenbergHeatKernel n s η) t =
      subLaplacian (heisenbergHeatKernel n t) η := by
  have h2t : (0 : ℝ) < 2 * t := by linarith
  have h4t : (0 : ℝ) < 4 * t := by linarith
  let dtF : ℝ → ℝ → ℝ := fun s lam ↦
    (4 * freqB s lam ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) - 4 * (n : ℝ) * freqA s lam) *
      freqKern n s η lam
  have hcont_fk : ∀ s, 0 < s → Continuous (freqKern n s η) := fun s _ ↦
    ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul
      (Real.continuous_exp.comp
        (((continuous_sCothR.comp (continuous_const.mul continuous_id)).div_const _).mul
          continuous_const |>.neg))).mul
      (((continuous_sinhRatioR.comp (continuous_const.mul continuous_id)).div_const _).pow n)
  let M₁ : ℝ := max (2 * t)⁻¹ 4
  let C_t : ℝ := (4 * (2 * t)⁻¹ ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 4 * (n : ℝ) * M₁) *
    (2 * t)⁻¹ ^ n
  have hdt_bd : ∀ s ∈ Ioo (t / 2) (2 * t), ∀ lam : ℝ,
      ‖dtF s lam‖ ≤ C_t * (1 + |lam|) ^ 1 * sinhRatioR (2 * t * lam) ^ n := fun s hs lam ↦ by
    have hs_pos : 0 < s := by linarith [hs.1]
    have h4s : 0 < 4 * s := by linarith
    have h4s_ge : 2 * t ≤ 4 * s := by linarith [hs.1]
    have hsr : sinhRatioR (4 * s * lam) ≤ sinhRatioR (2 * t * lam) :=
      sinhRatioR_le_of_le_abs (by
        rw [abs_mul (2 * t), abs_mul (4 * s), abs_of_pos h2t, abs_of_pos h4s]
        nlinarith [abs_nonneg lam])
    have hinv : (4 * s)⁻¹ ≤ (2 * t)⁻¹ := inv_anti₀ h2t h4s_ge
    have hB_le1 : freqB s lam ≤ (2 * t)⁻¹ := by
      rw [freqB, div_eq_inv_mul]
      exact (mul_le_mul hinv (sinhRatioR_le_one _) (sinhRatioR_pos _).le
        (inv_pos.mpr h2t).le).trans_eq (mul_one _)
    have hA_le : freqA s lam ≤ M₁ * (1 + |lam|) :=
      (freqA_le_lin hs_pos lam).trans (mul_le_mul_of_nonneg_right
        (max_le (hinv.trans (le_max_left _ _))
          (le_trans (by norm_num : (1 : ℝ) ≤ 4) (le_max_right _ _))) (by positivity))
    have hfk_bd : |freqKern n s η lam| ≤ (2 * t)⁻¹ ^ n * sinhRatioR (2 * t * lam) ^ n := by
      refine (abs_freqKern_le hs_pos η lam).trans ?_
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr h4s).le (sinhRatioR_pos _).le)
        (mul_le_mul hinv hsr (sinhRatioR_pos _).le (inv_pos.mpr h2t).le) n
    have hfac_bd : |4 * freqB s lam ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) - 4 * (n : ℝ) * freqA s lam| ≤
        (4 * (2 * t)⁻¹ ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 4 * (n : ℝ) * M₁) * (1 + |lam|) := by
      have htri : |4 * freqB s lam ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) - 4 * (n : ℝ) * freqA s lam| ≤
          4 * freqB s lam ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 4 * (n : ℝ) * freqA s lam := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by positivity)),
          abs_of_nonneg (mul_nonneg (by positivity) (freqA_pos hs_pos lam).le)]
      have hBsq : freqB s lam ^ 2 ≤ (2 * t)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (freqB_pos hs_pos lam).le hB_le1 2
      have hterm1 : 4 * freqB s lam ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ≤
          4 * (2 * t)⁻¹ ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) * (1 + |lam|) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBsq (by norm_num : (0 : ℝ) ≤ 4))
          (by positivity)).trans (le_mul_of_one_le_right (by positivity)
            (by linarith [abs_nonneg lam]))
      have hterm2 := mul_le_mul_of_nonneg_left hA_le (show 0 ≤ 4 * (n : ℝ) by positivity)
      linarith
    rw [Real.norm_eq_abs, abs_mul, pow_one]
    have := mul_le_mul hfac_bd hfk_bd (abs_nonneg _) (by positivity)
    dsimp only [C_t]; linarith
  have ht_mem : t ∈ Ioo (t / 2) (2 * t) := ⟨by linarith, by linarith⟩
  have hdt_int : HasDerivAt (fun s : ℝ ↦ ∫ lam : ℝ, freqKern n s η lam)
      (∫ lam : ℝ, dtF t lam) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (t / 2) (2 * t))
      (bound := fun lam ↦ C_t * (1 + |lam|) ^ 1 * sinhRatioR (2 * t * lam) ^ n)
      (isOpen_Ioo.mem_nhds ht_mem)
      (by filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
          exact (hcont_fk s (by linarith [hs.1])).aestronglyMeasurable)
      ((integrable_poly_mul_sinhRatioR_scale hn h4t ((4 * t)⁻¹ ^ n) 0).mono'
        (hcont_fk t ht).aestronglyMeasurable (Eventually.of_forall fun lam ↦ by
          simpa [Real.norm_eq_abs] using abs_freqKern_le ht η lam))
      ((((continuous_const.mul (((continuous_sinhRatioR.comp
          (continuous_const.mul continuous_id)).div_const _).pow 2)).mul continuous_const).sub
        (continuous_const.mul ((continuous_sCothR.comp
          (continuous_const.mul continuous_id)).div_const _))).mul (hcont_fk t ht)
        |>.aestronglyMeasurable)
      (Eventually.of_forall fun lam s hs ↦ hdt_bd s hs lam)
      (integrable_poly_mul_sinhRatioR_scale hn h2t C_t 1)
      (by filter_upwards [show ∀ᵐ lam : ℝ, lam ≠ 0 by rw [ae_iff]; simp] with lam hlam s hs
          exact hasDerivAt_freqKern_time (by linarith [hs.1]) hlam η)).2
  have htime_eq : deriv (fun s : ℝ ↦ heisenbergHeatKernel n s η) t =
      (1 / (2 * π ^ (n + 1))) * ∫ lam : ℝ, dtF t lam := by
    have hev : (fun s : ℝ ↦ heisenbergHeatKernel n s η) =ᶠ[𝓝 t]
        fun s ↦ (1 / (2 * π ^ (n + 1))) * ∫ lam : ℝ, freqKern n s η lam := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact heisenbergHeatKernel_eq_freqKern hn hs η
    rw [hev.deriv_eq]; exact (hdt_int.const_mul _).deriv
  have hnorm_single : ∀ (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) (s : ℝ),
      ‖v + s • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = ‖v‖ ^ 2 + 2 * v j * s + s ^ 2 :=
    fun v j s ↦ by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one,
      mul_one, sq_abs, real_inner_smul_right, EuclideanSpace.inner_single_right]; simp; ring
  have hderiv2_mul : ∀ (c : ℝ) (f : ℝ → ℝ), deriv (deriv (fun s ↦ c * f s)) 0 =
      c * deriv (deriv f) 0 := fun c f ↦ by
    have h1 : deriv (fun s ↦ c * f s) = fun s ↦ c * deriv f s :=
      funext fun s ↦ deriv_const_mul_field c
    rw [h1, deriv_const_mul_field]
  have hsub_j : ∀ j : Fin n,
      leftFieldX j (leftFieldX j (heisenbergHeatKernel n t)) η +
      leftFieldY j (leftFieldY j (heisenbergHeatKernel n t)) η =
      (1 / (2 * π ^ (n + 1))) * ∫ lam : ℝ,
        (4 * freqB t lam ^ 2 * (η.x j ^ 2 + η.y j ^ 2) - 4 * freqA t lam) *
          freqKern n t η lam ∧
      Integrable (fun lam : ℝ ↦
        (4 * freqB t lam ^ 2 * (η.x j ^ 2 + η.y j ^ 2) - 4 * freqA t lam) *
          freqKern n t η lam) := fun j ↦ by
    have hX := second_deriv_integral_cos_exp hn ht η.τ (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) (-2 * η.y j) (η.x j)
      fun s ↦ by
        rw [show ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + 2 * η.x j * s + s ^ 2 =
          ‖η.x + s • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 + ‖η.y‖ ^ 2 by rw [hnorm_single]; ring]
        positivity
    have hY := second_deriv_integral_cos_exp hn ht η.τ (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) (2 * η.x j) (η.y j)
      fun s ↦ by
        rw [show ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + 2 * η.y j * s + s ^ 2 =
          ‖η.x‖ ^ 2 + ‖η.y + s • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 by rw [hnorm_single]; ring]
        positivity
    have hXeq : leftFieldX j (leftFieldX j (heisenbergHeatKernel n t)) η =
        (1 / (2 * π ^ (n + 1))) * deriv (deriv (fun s : ℝ ↦
          ∫ lam : ℝ, Real.cos (lam * (η.τ + (-2 * η.y j) * s)) *
            Real.exp (-(freqA t lam * ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 2 * η.x j * s + s ^ 2))) *
            freqB t lam ^ n)) 0 := by
      rw [leftFieldX_sq_eq_second_deriv]
      rw [show (fun s : ℝ ↦ heisenbergHeatKernel n t (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =
          fun s ↦ (1 / (2 * π ^ (n + 1))) *
            ∫ lam : ℝ, Real.cos (lam * (η.τ + (-2 * η.y j) * s)) *
              Real.exp (-(freqA t lam * ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 2 * η.x j * s + s ^ 2))) *
              freqB t lam ^ n by
        ext s; rw [heisenbergHeatKernel_eq_freqKern hn ht]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
        simp only [freqKern, mul_x, mul_y, mul_τ, add_zero, inner_zero_right, zero_sub,
          real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, hnorm_single]
        rw [show lam * (η.τ + 2 * -(s * (1 * η.y j))) = lam * (η.τ + (-2 * η.y j) * s) by ring,
          show ‖η.x‖ ^ 2 + 2 * η.x j * s + s ^ 2 + ‖η.y‖ ^ 2 =
            ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + 2 * η.x j * s + s ^ 2 by ring]]
      exact hderiv2_mul _ _
    have hYeq : leftFieldY j (leftFieldY j (heisenbergHeatKernel n t)) η =
        (1 / (2 * π ^ (n + 1))) * deriv (deriv (fun s : ℝ ↦
          ∫ lam : ℝ, Real.cos (lam * (η.τ + (2 * η.x j) * s)) *
            Real.exp (-(freqA t lam * ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 2 * η.y j * s + s ^ 2))) *
            freqB t lam ^ n)) 0 := by
      rw [leftFieldY_sq_eq_second_deriv]
      rw [show (fun s : ℝ ↦ heisenbergHeatKernel n t (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =
          fun s ↦ (1 / (2 * π ^ (n + 1))) *
            ∫ lam : ℝ, Real.cos (lam * (η.τ + (2 * η.x j) * s)) *
              Real.exp (-(freqA t lam * ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 2 * η.y j * s + s ^ 2))) *
              freqB t lam ^ n by
        ext s; rw [heisenbergHeatKernel_eq_freqKern hn ht]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
        simp only [freqKern, mul_x, mul_y, mul_τ, add_zero, inner_zero_left, sub_zero,
          real_inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial, hnorm_single]
        rw [show lam * (η.τ + 2 * (s * (1 * η.x j))) = lam * (η.τ + (2 * η.x j) * s) by ring,
          show ‖η.x‖ ^ 2 + (‖η.y‖ ^ 2 + 2 * η.y j * s + s ^ 2) =
            ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + 2 * η.y j * s + s ^ 2 by ring]]
      exact hderiv2_mul _ _
    have hpt : ∀ lam : ℝ,
        ((((-2 * η.y j) ^ 2 * lam ^ 2 * (-1) - 2 * freqA t lam +
            4 * η.x j ^ 2 * freqA t lam ^ 2) * Real.cos (lam * η.τ) +
          4 * (-2 * η.y j) * η.x j * lam * freqA t lam * Real.sin (lam * η.τ)) *
            Real.exp (-(freqA t lam * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))) * freqB t lam ^ n) +
        ((((2 * η.x j) ^ 2 * lam ^ 2 * (-1) - 2 * freqA t lam +
            4 * η.y j ^ 2 * freqA t lam ^ 2) * Real.cos (lam * η.τ) +
          4 * (2 * η.x j) * η.y j * lam * freqA t lam * Real.sin (lam * η.τ)) *
            Real.exp (-(freqA t lam * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))) * freqB t lam ^ n) =
        (4 * freqB t lam ^ 2 * (η.x j ^ 2 + η.y j ^ 2) - 4 * freqA t lam) *
          freqKern n t η lam := fun lam ↦ by
      have hpyth : freqA t lam ^ 2 - lam ^ 2 = freqB t lam ^ 2 := by
        have hsq := sCothR_sq_sub_sq (4 * t * lam)
        simp only [freqA, freqB]; field_simp; linear_combination hsq
      simp only [freqKern]
      linear_combination 4 * (η.x j ^ 2 + η.y j ^ 2) * Real.cos (lam * η.τ) *
        Real.exp (-(freqA t lam * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))) * freqB t lam ^ n * hpyth
    refine ⟨?_, (hX.2.add hY.2).congr (Eventually.of_forall fun lam ↦ by
      simpa [mul_neg, mul_one, neg_mul] using hpt lam)⟩
    rw [hXeq, hYeq, hX.1, hY.1, ← mul_add, ← integral_add hX.2 hY.2]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun lam ↦ by
      simpa [mul_neg, mul_one, neg_mul] using hpt lam)
  rw [htime_eq, subLaplacian_def]; simp_rw [fun j ↦ (hsub_j j).1]; rw [← Finset.mul_sum]; congr 1
  rw [← integral_finsetSum _ fun j _ ↦ (hsub_j j).2]
  refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
  have hnorm_sq : ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 = ∑ j : Fin n, (η.x j ^ 2 + η.y j ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  change dtF t lam = ∑ j : Fin n,
    (4 * freqB t lam ^ 2 * (η.x j ^ 2 + η.y j ^ 2) - 4 * freqA t lam) * freqKern n t η lam
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hnorm_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [dtF]; ring

end HeatEquation
end HeisenbergGroupN
end
