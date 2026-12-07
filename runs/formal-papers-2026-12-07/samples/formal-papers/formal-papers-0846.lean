public section

namespace Papers.arxiv_2504_21234

open Filter MeasureTheory

open scoped ENNReal Topology FourierTransform Matrix Matrix.Norms.L2Operator RealInnerProductSpace

theorem exists_selfHet_cramerRao_equality_fin4 :
    ∃ (μ : Measure (Fin 4)) (_ : IsProbabilityMeasure μ)
      (S : (Fin 3 → ℝ) →L[ℝ] Lp ℝ 2 μ) (h_hat ω_hat φ_hat : Fin 4 → ℝ),
      let M := selfHetFIM (fun _ ↦ 1) 1 1 1 0
      M.PosDef ∧ InformationTheory.fisherMatrix S = M ∧
      MemLp h_hat 2 μ ∧ MemLp ω_hat 2 μ ∧ MemLp φ_hat 2 μ ∧
      (∀ v w : Fin 3 → ℝ, w ⬝ᵥ v = ∫ x, (w ⬝ᵥ (![h_hat x, ω_hat x, φ_hat x] -
        fun a ↦ ∫ y, ![h_hat y, ω_hat y, φ_hat y] a ∂μ)) * (S v) x ∂μ) ∧
      (∫ x, ω_hat x ∂μ = 1) ∧
      (∫ x, (ω_hat x - ∫ y, ω_hat y ∂μ) ^ 2 ∂μ = M⁻¹ 1 1) := by
  have hprob := isProbabilityMeasure_unifFin4
  let M := selfHetFIM (fun _ ↦ 1) 1 1 1 0
  have hM : M.PosDef := posDef_selfHetFIM (fun _ ↦ 1) 1 1 1 0 one_pos one_ne_zero one_ne_zero
    continuousOn_const ⟨0, ⟨le_rfl, zero_le_one⟩, one_ne_zero⟩
  obtain ⟨L, hLM⟩ := exists_gram_factor hM
  let s : Fin 3 → Fin 4 → ℝ := fun j x ↦ ∑ k : Fin 3, L k j * radFin4 k x
  let g : Fin 3 → Lp ℝ 2 unifFin4 := fun j ↦ (MemLp.of_discrete (p := 2)).toLp (s j)
  let S : (Fin 3 → ℝ) →L[ℝ] Lp ℝ 2 unifFin4 :=
    ∑ j : Fin 3, (ContinuousLinearMap.proj (R := ℝ) j).smulRight (g j)
  have hs_ae : ∀ v : Fin 3 → ℝ, ∀ᵐ x ∂unifFin4, (S v) x = ∑ j : Fin 3, v j * s j x := fun v ↦ by
    have hsum : S v = v 0 • g 0 + v 1 • g 1 + v 2 • g 2 := by
      simp [S, Fin.sum_univ_three, add_assoc]
    have hg : ∀ j : Fin 3, ∀ᵐ x ∂unifFin4, (v j • g j) x = v j * s j x := fun j ↦ by
      filter_upwards [Lp.coeFn_smul (v j) (g j),
        (MemLp.of_discrete (p := 2) (μ := unifFin4) (f := s j)).coeFn_toLp] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [Lp.coeFn_add (v 0 • g 0 + v 1 • g 1) (v 2 • g 2),
      Lp.coeFn_add (v 0 • g 0) (v 1 • g 1), hg 0, hg 1, hg 2] with x ha1 ha2 h0 h1 h2
    rw [hsum, ha1, Pi.add_apply, ha2, Pi.add_apply, h0, h1, h2, Fin.sum_univ_three]
  have hrad_mean : ∀ k : Fin 3, ∫ x, radFin4 k x ∂unifFin4 = 0 := fun k ↦ by
    rw [integral_unifFin4, Fin.sum_univ_four]; fin_cases k <;> norm_num [radFin4]
  have hrad_orth : ∀ k l : Fin 3,
      ∫ x, radFin4 k x * radFin4 l x ∂unifFin4 = if k = l then 1 else 0 := fun k l ↦ by
    rw [integral_unifFin4, Fin.sum_univ_four]; fin_cases k <;> fin_cases l <;> norm_num [radFin4]
  have hs_mean : ∀ j : Fin 3, ∫ x, s j x ∂unifFin4 = 0 := fun j ↦ by
    simp_rw [s, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_const_mul,
      hrad_mean, mul_zero, Finset.sum_const_zero]
  have hs_gram : ∀ i j : Fin 3, ∫ x, s i x * s j x ∂unifFin4 = M i j := fun i j ↦ by
    have hpt : (fun x ↦ s i x * s j x) = fun x ↦
        ∑ k : Fin 3, ∑ l : Fin 3, (L k i * L l j) * (radFin4 k x * radFin4 l x) :=
      funext fun x ↦ by simp [s, Fin.sum_univ_three]; ring
    rw [hpt, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_const_mul, hrad_orth]
    rw [← hLM, Matrix.mul_apply]; simp [Matrix.transpose_apply, Fin.sum_univ_three]
  have hFIM : InformationTheory.fisherMatrix S = M := by
    ext i j; rw [InformationTheory.fisherMatrix_apply_eq_integral, ← hs_gram i j]
    exact integral_congr_ae (by
      filter_upwards [hs_ae (Pi.single i 1), hs_ae (Pi.single j 1)] with x h1 h2
      rw [h1, h2]; simp [Pi.single_apply])
  let κ_hat : Fin 4 → (Fin 3 → ℝ) := fun x a ↦ ∑ j : Fin 3, M⁻¹ a j * s j x + ![1, 1, 0] a
  have hκ_mean : ∀ a : Fin 3, ∫ y, κ_hat y a ∂unifFin4 = ![1, 1, 0] a := fun a ↦ by
    have h1 : ∫ y, (∑ j : Fin 3, M⁻¹ a j * s j y) ∂unifFin4 = 0 := by
      simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_const_mul,
        hs_mean, mul_zero, Finset.sum_const_zero]
    rw [show (fun y ↦ κ_hat y a) = fun y ↦ (∑ j : Fin 3, M⁻¹ a j * s j y) + ![1, 1, 0] a from
        rfl, integral_add Integrable.of_finite Integrable.of_finite, h1, zero_add,
      integral_const, probReal_univ, one_smul]
  have hunitM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hcov : ∀ v w : Fin 3 → ℝ,
      w ⬝ᵥ v = ∫ x, (w ⬝ᵥ (![κ_hat x 0, κ_hat x 1, κ_hat x 2] -
        fun a ↦ ∫ y, ![κ_hat y 0, κ_hat y 1, κ_hat y 2] a ∂unifFin4)) * (S v) x ∂unifFin4 := by
    intro v w
    have hvec : ∀ x, ![κ_hat x 0, κ_hat x 1, κ_hat x 2] = κ_hat x :=
      fun x ↦ funext fun a ↦ by fin_cases a <;> rfl
    simp_rw [hvec, hκ_mean]
    have hcongr : ∫ x, (w ⬝ᵥ (κ_hat x - ![1, 1, 0])) * (S v) x ∂unifFin4 =
        ∫ x, ∑ a : Fin 3, ∑ b : Fin 3, ∑ l : Fin 3,
          w a * M⁻¹ a b * v l * (s b x * s l x) ∂unifFin4 := integral_congr_ae (by
      filter_upwards [hs_ae v] with x hxv
      simp only [hxv, dotProduct, Pi.sub_apply, κ_hat, add_sub_cancel_right, Fin.sum_univ_three]
      ring)
    rw [hcongr]
    simp only [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_const_mul, hs_gram]
    calc w ⬝ᵥ v = ∑ a : Fin 3, ∑ l : Fin 3, w a * (1 : Matrix (Fin 3) (Fin 3) ℝ) a l * v l := by
          simp [dotProduct, Matrix.one_apply, Fin.sum_univ_three]
      _ = ∑ a : Fin 3, ∑ l : Fin 3, w a * (M⁻¹ * M) a l * v l := by
          rw [Matrix.nonsing_inv_mul M hunitM]
      _ = _ := by simp only [Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hω_mean : ∫ x, κ_hat x 1 ∂unifFin4 = 1 := by simpa using hκ_mean 1
  have hω_var : ∫ x, (κ_hat x 1 - ∫ y, κ_hat y 1 ∂unifFin4) ^ 2 ∂unifFin4 = M⁻¹ 1 1 := by
    rw [hω_mean]
    have hpt : (fun x ↦ (κ_hat x 1 - 1) ^ 2) =
        fun x ↦ ∑ j : Fin 3, ∑ l : Fin 3, (M⁻¹ 1 j * M⁻¹ 1 l) * (s j x * s l x) :=
      funext fun x ↦ by
        rw [show κ_hat x 1 - 1 = ∑ j : Fin 3, M⁻¹ 1 j * s j x by simp [κ_hat], sq]
        simp [Fin.sum_univ_three]; ring
    rw [hpt, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_const_mul, hs_gram]
    have hsym_inv := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).inv
    calc ∑ j : Fin 3, ∑ l : Fin 3, M⁻¹ 1 j * M⁻¹ 1 l * M j l
        = ∑ j : Fin 3, M⁻¹ 1 j * (M * M⁻¹) j 1 := Finset.sum_congr rfl fun j _ ↦ by
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [show M⁻¹ 1 l = M⁻¹ l 1 from congrFun (congrFun hsym_inv l) 1]; ring
      _ = ∑ j : Fin 3, M⁻¹ 1 j * (1 : Matrix (Fin 3) (Fin 3) ℝ) j 1 := by
          rw [Matrix.mul_nonsing_inv M hunitM]
      _ = M⁻¹ 1 1 := by simp [Matrix.one_apply]
  exact ⟨unifFin4, hprob, S, (fun x ↦ κ_hat x 0), (fun x ↦ κ_hat x 1), (fun x ↦ κ_hat x 2),
    hM, hFIM, MemLp.of_discrete, MemLp.of_discrete, MemLp.of_discrete, hcov, hω_mean, hω_var⟩

end Papers.arxiv_2504_21234
end
