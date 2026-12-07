@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform

open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

section SpatialBump

lemma tsupport_fourier_schwartzMul_modelPhase {k : ℕ} {M c_eta A K δ R : ℝ}
    (hK : 1 ≤ K) (hA : 1 ≤ A) (hδ_le : δ ≤ (1 / 2 : ℝ) * K⁻¹ ^ 2)
    (hR_ge : (2 + (M + 1) * (A + 4) * (k + 1 : ℝ)) * K ^ 2 ≤ R)
    {η : ℝ → ℝ} (hη : IsModelCurve η M c_eta) {σ : Fin k → ℝ} (hσ : IsSignTuple σ)
    {α : EuclideanSpace ℝ (Fin (k + 1))} (hα : ∀ i, |α i| ≤ 2)
    (ψ H : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ))
    (hψ : tsupport (𝓕 (ψ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
      Metric.ball 0 (1 / (4 * R)))
    (hH : tsupport (𝓕 (H : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
      hypersurfaceVerticalNbhd (modelPhase η σ) δ (hypersurfaceCube α ((A + 1) * K⁻¹))) :
    tsupport (𝓕 (sepSchMul ψ H : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
      hypersurfaceVerticalNbhd (modelPhase η σ) (K⁻¹ ^ 2)
        (hypersurfaceCube α ((A + 2) * K⁻¹)) := by
  have hK_pos : 0 < K := by linarith
  have hM : 0 ≤ M := hη.1
  let C_grad : ℝ := 2 + (M + 1) * (A + 4) * (k + 1 : ℝ)
  have hCg_ge2 : 2 ≤ C_grad := by
    have : 0 ≤ (M + 1) * (A + 4) * (k + 1 : ℝ) := by positivity
    dsimp [C_grad]; linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_ge
  have hr_pos : 0 < 1 / (2 * R) := by positivity
  have hthick := tsupp_four_sepSchMul_sub hr_pos ψ H
    (by rw [show (1 / (2 * R)) / 2 = 1 / (4 * R) by ring]; exact hψ)
  intro ξ hξ
  obtain ⟨ζ, hζ_supp, hζ_dist⟩ := Metric.mem_thickening_iff.mp (hthick hξ)
  have hζ := hH hζ_supp
  rw [mem_hypersurfaceVerticalNbhd_iff] at hζ ⊢
  have hdist : ‖ξ - ζ‖ < 1 / (2 * R) := by simpa [dist_eq_norm] using hζ_dist
  have hR_ge_K : K ≤ R := by
    calc K ≤ 2 * K ^ 2 := by nlinarith
      _ ≤ C_grad * K ^ 2 := mul_le_mul_of_nonneg_right hCg_ge2 (sq_nonneg K)
      _ ≤ R := hR_ge
  have hinv_le : 1 / (2 * R) ≤ K⁻¹ / 2 := by
    rw [one_div, mul_inv, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (inv_anti₀ hK_pos hR_ge_K) zero_le_two
  have hCg_inv : C_grad * (1 / (2 * R)) ≤ (1 / 2 : ℝ) * K⁻¹ ^ 2 := by
    have h1 : C_grad / (2 * R) ≤ 1 / (2 * K ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc C_grad * (1 / (2 * R)) = C_grad / (2 * R) := by ring
      _ ≤ 1 / (2 * K ^ 2) := h1
      _ = (1 / 2 : ℝ) * K⁻¹ ^ 2 := by field_simp [hK_pos.ne']
  constructor
  · rw [mem_hypersurfaceCube_iff]
    intro i
    have h1 := mem_hypersurfaceCube_iff.mp hζ.1 i
    have h2 : |ξ i.castSucc - ζ i.castSucc| ≤ ‖ξ - ζ‖ := by
      simpa [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (ξ - ζ) i.castSucc
    simp only [hypersurfaceHorizProj_apply] at h1 ⊢
    calc |ξ i.castSucc - α i| = |(ξ i.castSucc - ζ i.castSucc) + (ζ i.castSucc - α i)| := by
          congr 1; ring
      _ ≤ |ξ i.castSucc - ζ i.castSucc| + |ζ i.castSucc - α i| := abs_add_le _ _
      _ ≤ K⁻¹ / 2 + (A + 1) * K⁻¹ / 2 := add_le_add (h2.trans (hdist.le.trans hinv_le)) h1
      _ = (A + 2) * K⁻¹ / 2 := by ring
  · have hproj_norm :
        ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ ≤ ‖ξ - ζ‖ := by
      have hsq :
          ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ ^ 2 ≤ ‖ξ - ζ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        have hsum_eq :
            ∑ i : Fin (k + 1),
              ‖(hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ) i‖ ^ 2 =
            ∑ i : Fin (k + 1), ‖(ξ - ζ) i.castSucc‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [hsum_eq]; linarith [sq_nonneg ‖(ξ - ζ) (Fin.last (k + 1))‖]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
    have hproj_lt1 : ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ ≤ 1 := by
      have h1 : 1 / (2 * R) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      exact hproj_norm.trans (hdist.le.trans h1)
    have hζ_coord : ∀ i : Fin (k + 1), |hypersurfaceHorizProj ζ i| ≤ A + 3 := fun i ↦ by
      have h1 := mem_hypersurfaceCube_iff.mp hζ.1 i
      have hK_inv1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
      calc |hypersurfaceHorizProj ζ i|
          = |(hypersurfaceHorizProj ζ i - α i) + α i| := by congr 1; ring
        _ ≤ |hypersurfaceHorizProj ζ i - α i| + |α i| := abs_add_le _ _
        _ ≤ (A + 1) * K⁻¹ / 2 + 2 := add_le_add h1 (hα i)
        _ ≤ (A + 1) * 1 / 2 + 2 := by gcongr
        _ ≤ A + 3 := by linarith
    have hgrad_le : ‖modelGrad η σ (hypersurfaceHorizProj ζ)‖ ≤
        1 + (M + 1) * (A + 3) * (k + 1 : ℝ) := by
      have hle_raw : ‖modelGrad η σ (hypersurfaceHorizProj ζ)‖ ≤
          ‖modelRawNormal η σ (hypersurfaceHorizProj ζ)‖ := by
        have hsq : ‖modelGrad η σ (hypersurfaceHorizProj ζ)‖ ^ 2 ≤
            ‖modelRawNormal η σ (hypersurfaceHorizProj ζ)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          conv_rhs => rw [Fin.sum_univ_castSucc]
          simp only [modelRawNormal_castSucc, modelRawNormal_last]
          linarith [sq_nonneg ‖(-1 : ℝ)‖]
        exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
      exact hle_raw.trans (norm_modelRawNormal_le hη hσ (by linarith) hζ_coord)
    have hφ_diff : |modelPhase η σ (hypersurfaceHorizProj ξ) -
        modelPhase η σ (hypersurfaceHorizProj ζ)| ≤
        (1 + (M + 1) * (A + 3) * (k + 1 : ℝ) + (M + 1) / 2) * ‖ξ - ζ‖ := by
      have htay := abs_modelPhase_taylor_error_le hη hσ
        (hypersurfaceHorizProj ζ) (hypersurfaceHorizProj ξ)
      have hlin : |⟪modelGrad η σ (hypersurfaceHorizProj ζ),
          hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ⟫| ≤
          (1 + (M + 1) * (A + 3) * (k + 1 : ℝ)) * ‖ξ - ζ‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hgrad_le hproj_norm (norm_nonneg _) (by positivity))
      have hquad : ((M + 1) / 2) * ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ ^ 2 ≤
          ((M + 1) / 2) * ‖ξ - ζ‖ := by
        have hsq :
            ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ ^ 2 ≤ ‖ξ - ζ‖ := by
          calc ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ ^ 2
              = ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ *
                  ‖hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ‖ := sq _
            _ ≤ 1 * ‖ξ - ζ‖ := mul_le_mul hproj_lt1 hproj_norm (norm_nonneg _) zero_le_one
            _ = ‖ξ - ζ‖ := one_mul _
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      calc |modelPhase η σ (hypersurfaceHorizProj ξ) -
              modelPhase η σ (hypersurfaceHorizProj ζ)|
          = |(modelPhase η σ (hypersurfaceHorizProj ξ) -
                modelPhase η σ (hypersurfaceHorizProj ζ) -
              ⟪modelGrad η σ (hypersurfaceHorizProj ζ),
                hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ⟫) +
              ⟪modelGrad η σ (hypersurfaceHorizProj ζ),
                hypersurfaceHorizProj ξ - hypersurfaceHorizProj ζ⟫| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ ((M + 1) / 2) * ‖ξ - ζ‖ +
              (1 + (M + 1) * (A + 3) * (k + 1 : ℝ)) * ‖ξ - ζ‖ :=
            add_le_add (htay.trans hquad) hlin
        _ = (1 + (M + 1) * (A + 3) * (k + 1 : ℝ) + (M + 1) / 2) * ‖ξ - ζ‖ := by ring
    have hlast_le : |ξ (Fin.last (k + 1)) - ζ (Fin.last (k + 1))| ≤ ‖ξ - ζ‖ := by
      simpa [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (ξ - ζ) (Fin.last (k + 1))
    have hcoef_le : 1 + (1 + (M + 1) * (A + 3) * (k + 1 : ℝ) + (M + 1) / 2) ≤ C_grad := by
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
      dsimp [C_grad]; nlinarith
    calc |ξ (Fin.last (k + 1)) - modelPhase η σ (hypersurfaceHorizProj ξ)|
        = |(ξ (Fin.last (k + 1)) - ζ (Fin.last (k + 1))) +
            (ζ (Fin.last (k + 1)) - modelPhase η σ (hypersurfaceHorizProj ζ)) -
            (modelPhase η σ (hypersurfaceHorizProj ξ) -
              modelPhase η σ (hypersurfaceHorizProj ζ))| := by congr 1; ring
      _ ≤ |ξ (Fin.last (k + 1)) - ζ (Fin.last (k + 1))| +
            |ζ (Fin.last (k + 1)) - modelPhase η σ (hypersurfaceHorizProj ζ)| +
            |modelPhase η σ (hypersurfaceHorizProj ξ) -
              modelPhase η σ (hypersurfaceHorizProj ζ)| :=
            (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ ‖ξ - ζ‖ + δ +
            (1 + (M + 1) * (A + 3) * (k + 1 : ℝ) + (M + 1) / 2) * ‖ξ - ζ‖ :=
            add_le_add (add_le_add hlast_le hζ.2) hφ_diff
      _ = δ +
            (1 + (1 + (M + 1) * (A + 3) * (k + 1 : ℝ) + (M + 1) / 2)) * ‖ξ - ζ‖ := by ring
      _ ≤ (1 / 2 : ℝ) * K⁻¹ ^ 2 + C_grad * (1 / (2 * R)) :=
            add_le_add hδ_le (mul_le_mul hcoef_le hdist.le (norm_nonneg _) (by linarith))
      _ ≤ (1 / 2 : ℝ) * K⁻¹ ^ 2 + (1 / 2 : ℝ) * K⁻¹ ^ 2 := add_le_add_right hCg_inv _
      _ = K⁻¹ ^ 2 := by ring

end SpatialBump
end MeasureTheory
end
